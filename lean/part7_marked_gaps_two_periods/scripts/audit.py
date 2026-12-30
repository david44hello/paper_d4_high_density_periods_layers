#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 1.10 - Allow private helpers and ordinary imports while checking the public comparison theorems.
# Author Dave Goel
"""Audit the MarkedGaps sources, comparison targets and declarations in CLAIM_MAP.tsv."""

import argparse
from collections import Counter
import csv
import io
import json
import os
from pathlib import Path
import re
from shutil import which
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
LIBRARY, SOLUTION, CHALLENGE = TARGETS = ("MarkedGaps", "RegistrySolution", "RegistryChallenge")
THEOREMS = (
    "MarkedGaps.checkerboard_rigidity",
    "MarkedGaps.gaussian_comparison",
    "MarkedGaps.marked_gap",
)
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
HEADER = ["paper", "declaration", "status", "scope", "comparator"]
IDENT = r"[^\W\d][\w']*"
NAME = re.compile(rf"{IDENT}(?:\.{IDENT})*")
REPORT = re.compile(
    rf"^'({NAME.pattern})' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",
    re.MULTILINE,
)
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|unsafe|extern|implemented_by|csimp|"
    r"native_decide|native|ofReduceBool|ofReduceNat|trustCompiler|skipKernelTC)\b"
    r"|#(?:eval|reduce)\b"
)
IMPORT = re.compile(rf"^(?:public\s+)?import\s+({NAME.pattern})$")
DECL = re.compile(
    rf"^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|public|private|protected)\s+)*"
    rf"(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|example)\b"
    rf"(?:\s+({NAME.pattern}))?"
)
HOLE = ":= by sorry"


def read_text(filename):
    return (ROOT / filename).read_text(encoding="utf-8")


def check_comparator(config):
    if not isinstance(config, dict):
        raise ValueError("comparator.json must contain an object")
    for field, expected in (("challenge_module", CHALLENGE), ("solution_module", SOLUTION),
                            ("definition_names", [])):
        if config.get(field) != expected:
            raise ValueError(f"comparator.json: expected {field} = {expected!r}")
    for field, expected in (("theorem_names", THEOREMS), ("permitted_axioms", PERMITTED)):
        values = config.get(field)
        if (not isinstance(values, list) or not all(isinstance(item, str) for item in values)
                or sorted(values) != sorted(expected)):
            raise ValueError(f"comparator.json: expected {field} to list exactly {sorted(expected)}")


def read_claims(stream):
    rows = csv.reader(stream, delimiter="\t", strict=True)
    if next(rows, []) != HEADER:
        raise ValueError("CLAIM_MAP.tsv: expected header " + "\t".join(HEADER))
    locations, compared = {}, []
    mapped = unmapped = 0
    for row in rows:
        if not row:
            continue
        label = f"CLAIM_MAP.tsv:{rows.line_num}"
        if len(row) != len(HEADER) or row[4] not in ("yes", "no"):
            raise ValueError(f"{label}: expected five columns ending in yes or no")
        cell = row[1].strip()
        if not cell:
            if row[4] == "yes":
                raise ValueError(f"{label}: missing comparison declaration")
            unmapped += 1
            continue
        for item in cell.split(";"):
            name = item.strip()
            if not NAME.fullmatch(name):
                raise ValueError(f"{label}: invalid declaration {name!r}")
            if row[4] == "yes":
                compared.append(name)
            elif name in THEOREMS:
                raise ValueError(f"{label}: {name} must be marked yes")
            locations.setdefault(name, set()).add(rows.line_num)
        mapped += 1
    if Counter(compared) != Counter(THEOREMS):
        raise ValueError(f"CLAIM_MAP.tsv: expected one yes for each of {', '.join(THEOREMS)}")
    return locations, mapped, unmapped


def lean_code(source):
    """Mask comments and strings, preserving line numbers and character offsets."""
    token = re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
    block = re.compile(r'/-|-/')
    output, depth, offset = [], 0, 0
    while match := (block if depth else token).search(source, offset):
        if not depth:
            output.append(source[offset:match.start()])
            start = match.start()
        offset = match.end()
        if match[0] == "/-":
            depth += 1
        elif match[0] == "-/":
            depth -= 1
        if not depth:
            output.append(re.sub(r"[^\n]", " ", source[start:offset]))
    if depth:
        raise ValueError("Unterminated block comment")
    return "".join(output) + source[offset:]


def without_open_goals(code, source):
    """Match literal proof bodies to the three named theorems in the challenge."""
    scopes, goals, lines = [], [], []
    pending = None
    for number, (line, raw) in enumerate(zip(code.split("\n"), source.split("\n")), 1):
        command = line.strip()
        scope = re.fullmatch(r"(?:.*\s)?(namespace|section)(?:\s+(\S+))?", command)
        decl = DECL.match(command)
        if scope:
            scopes.append(scope[2] if scope[1] == "namespace" else "")
            pending = None
        elif command == "end" or command.startswith("end "):
            if scopes:
                scopes.pop()
            pending = None
        elif decl:
            pending = None
            if decl[1] == "theorem" and decl[2]:
                pending = ".".join(filter(None, [*scopes, decl[2]]))
        if ":=" in line:
            if line.endswith(HOLE) and raw.endswith(HOLE):
                if pending not in THEOREMS or line.count(":=") != 1:
                    raise ValueError(f"{CHALLENGE}.lean:{number}: misplaced open goal")
                goals.append(pending)
                line = line[:-len(HOLE)]
            pending = None
        lines.append(line)
    if Counter(goals) != Counter(THEOREMS):
        raise ValueError(f"{CHALLENGE}.lean: expected one literal '{HOLE}' for each of {', '.join(THEOREMS)}")
    return "\n".join(lines)


def check_certificate(code):
    """The finite check in Boxes.lean uses kernel reduction explicitly."""
    theorem = re.search(r"(?m)^[ \t]*(?:public\s+)?theorem\s+certificate\b.*(?:\n[ \t]+.*)*", code)
    if not theorem or not re.search(r":=\s*by\s+decide\s+\+kernel\s*$", theorem[0]):
        raise ValueError("expected the finite certificate to use decide +kernel")


def scan_module(module, source):
    code = lean_code(source)
    if module == CHALLENGE:
        code = without_open_goals(code, source)
    if not re.match(r"\s*module[ \t]*(?:\n|$)", code):
        raise ValueError("missing module header")
    if match := FORBIDDEN.search(code):
        number = code.count("\n", 0, match.start()) + 1
        raise ValueError(f"line {number}: forbidden construct {match[0]}")
    imports = set()
    public_section = False
    for number, line in enumerate(code.splitlines(), 1):
        command = line.strip()
        if re.fullmatch(r"(?:@\[expose\]\s*)?public section(?:\s+\S+)?", command):
            public_section = True
        if match := IMPORT.fullmatch(command):
            imports.add(match[1])
        # Both kinds of import contribute to reachability. Only the comparison
        # theorems need this visibility check. Lean checks every mapped export.
        decl = DECL.match(command)
        if decl and (decl[2] in THEOREMS or f"{LIBRARY}.{decl[2]}" in THEOREMS):
            modifiers = command[:decl.start(1)].split()
            if "private" in modifiers or not (public_section or "public" in modifiers):
                raise ValueError(f"line {number}: expected public comparison theorem {decl[2]}")
    if module == "MarkedGaps.Boxes":
        check_certificate(code)
    return imports


def check_modules(graph):
    for module in (*TARGETS, "PrintAxioms"):
        if module not in graph:
            raise ValueError(f"Missing {module}.lean")
    library = {name for name in graph if name.startswith(LIBRARY + ".")}
    if not library:
        raise ValueError("Missing MarkedGaps library sources")
    for module, imports in graph.items():
        for name in imports:
            if name in {CHALLENGE, "PrintAxioms"} or (name == SOLUTION and module != "PrintAxioms"):
                raise ValueError(f"{module}: unexpected import {name}")
            if name.startswith(LIBRARY + ".") and name not in library:
                raise ValueError(f"{module}: missing module {name}")
    if not graph[SOLUTION].intersection(library | {LIBRARY}):
        raise ValueError(f"{SOLUTION}: missing import of the proof library")
    seen, pending = set(), [LIBRARY]
    while pending:
        module = pending.pop()
        if module not in seen:
            seen.add(module)
            pending.extend(graph[module] & library)
    if library - seen:
        raise ValueError(f"Unused library modules: {', '.join(sorted(library - seen))}")


def fail_walk(error):
    raise error


def scan_sources():
    graph, errors = {}, []
    for directory, subdirs, files in os.walk(ROOT, onerror=fail_walk):
        if Path(directory) == ROOT:
            subdirs[:] = sorted(name for name in subdirs if name not in {".git", ".lake"})
        for filename in sorted(files):
            if not filename.endswith(".lean"):
                continue
            path = (Path(directory) / filename).relative_to(ROOT)
            parts = path.with_suffix("").parts
            module = ".".join(parts)
            if not all(re.fullmatch(IDENT, part) for part in parts) or (
                    parts[0] != LIBRARY and module not in (*TARGETS, "PrintAxioms")):
                errors.append(f"Unexpected Lean source: {path}")
                continue
            try:
                graph[module] = scan_module(module, read_text(path))
            except ValueError as error:
                errors.append(f"{path}: {error}")
    if errors:
        raise ValueError("\n" + "\n".join(errors))
    check_modules(graph)


def toolchain_path():
    """Use the installed pinned binaries directly, avoiding automatic toolchain installation."""
    pin = read_text("lean-toolchain").strip().replace("/", "--").replace(":", "---")
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    binaries = home / "toolchains" / pin / "bin"
    if (binaries / "lake").is_file() and (binaries / "lean").is_file():
        return str(binaries) + os.pathsep + os.environ["PATH"]
    lake, elan = which("lake"), which("elan")
    if not lake or (elan and Path(lake).samefile(elan)):
        raise ValueError("Install the pinned Lean toolchain locally before auditing")
    return os.environ["PATH"]


def local_environment():
    """Require preinstalled dependencies and disable remote Git and cache downloads."""
    manifest = json.loads(read_text("lake-manifest.json"))
    if manifest.get("name") != "marked_gaps":
        raise ValueError("Expected package marked_gaps in lake-manifest.json")
    packages = ROOT / manifest["packagesDir"]
    for entry in manifest["packages"]:
        if not (packages / entry["name"] / entry["configFile"]).is_file():
            raise ValueError(f"Missing local dependency {entry['name']}")
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        raise ValueError("Missing local Mathlib.olean. Install the pinned Mathlib build before auditing.")
    return dict(os.environ, PATH=toolchain_path(), GIT_ALLOW_PROTOCOL="file", GIT_TERMINAL_PROMPT="0",
                MATHLIB_NO_CACHE_ON_UPDATE="1")


def probe(names):
    env = local_environment()
    subprocess.run(["lake", "--no-cache", "build", *TARGETS], cwd=ROOT, env=env, stdout=sys.stderr, check=True)
    subprocess.run(["lake", "env", "lean", "PrintAxioms.lean"], cwd=ROOT, env=env,
                   stdout=sys.stderr, check=True)
    # Keep the challenge separate. Check the solution's exports, then the whole claim map.
    query_axioms(SOLUTION, THEOREMS, env)
    return query_axioms(LIBRARY, names, env)


def query_axioms(module, names, env):
    query = f"import {module}\n" + "".join(f"#print axioms {name}\n" for name in names)
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, env=env,
                         input=query, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         encoding="utf-8")
    if run.returncode:
        sys.stderr.write(run.stdout)
        run.check_returncode()
    return parse_reports(names, run.stdout)


def parse_reports(names, output):
    reports = {}
    for match in REPORT.finditer(output):
        name, listing = match.groups()
        if name in reports:
            raise ValueError(f"Duplicate axiom report for {name}")
        axioms = {a.strip() for a in listing.split(",")} if listing else set()
        extra = axioms - PERMITTED
        if extra:
            raise ValueError(f"{name} has unapproved dependencies: {', '.join(sorted(extra))}")
        reports[name] = sorted(axioms)
    expected = set(names)
    if reports.keys() != expected:
        raise ValueError(f"Axiom reports differ from requested declarations: missing {sorted(expected - reports.keys())}, "
                         f"unexpected {sorted(reports.keys() - expected)}")
    return reports


def markdown(reports, locations, mapped, unmapped):
    lines = ["# Kernel axiom audit", "",
             f"Lean reported dependencies for {len(reports)} distinct declarations in "
             f"{mapped} mapped rows of CLAIM_MAP.tsv. Rows without a declaration: {unmapped}.", "",
             "The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. "
             "CLAIM_MAP.tsv describes the scope of each statement.", "",
             "| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |", "| --- | --- | --- |"]
    for name, axioms in sorted(reports.items()):
        uses = ", ".join(f"`{a}`" for a in axioms) or "None"
        references = ", ".join(str(n) for n in sorted(locations[name]))
        lines.append(f"| `{name}` | {references} | {uses} |")
    return "\n".join(lines) + "\n"


def expect_failure(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise ValueError(f"Self-test: {check.__name__} accepted invalid input {args!r}")


def test_sources():
    header = "module\npublic import Mathlib\n@[expose] public section\nnamespace MarkedGaps\n"
    goals = "".join(f"theorem {name.split('.')[-1]} :\n    True := by sorry\n" for name in THEOREMS)
    challenge = header + goals + "end MarkedGaps\n"
    scan_module(CHALLENGE, challenge)
    for broken in (challenge + goals, challenge.replace("marked_gap", "other"),
                   challenge.replace("theorem marked_gap", "private theorem marked_gap"),
                   challenge.replace("public section", "section"),
                   challenge.replace("namespace MarkedGaps", "namespace Other"),
                   challenge.replace(HOLE, ":= by  sorry", 1),
                   challenge.replace(HOLE, ":= by trivial -- " + HOLE, 1),
                   challenge.replace(HOLE, ":= by\n  have h : True " + HOLE, 1),
                   challenge + "example : True := by admit\n"):
        expect_failure(scan_module, CHALLENGE, broken)
    sample = header + '/- /- axiom -/ sorry -/\ndef label := "--"\ntheorem certificate : True := by decide +kernel\n'
    scan_module("MarkedGaps.Boxes", sample)
    expect_failure(scan_module, "MarkedGaps.Boxes",
                   sample.replace("decide +kernel", "decide") + "example : True := by decide +kernel\n")
    helper = ("module\nimport MarkedGaps.Base\npublic import Mathlib\n"
              "private def flag : Bool := true\nprivate lemma valid : True := by trivial\n")
    if scan_module("MarkedGaps.Helper", helper) != {"MarkedGaps.Base", "Mathlib"}:
        raise ValueError("Self-test: missing an ordinary or public import")
    for token in ("sorry", "admit", "sorryAx", "axiom", "unsafe", "native_decide", "decide +native",
                  "decide /- comment -/ +native", "Lean.ofReduceBool", "debug.skipKernelTC"):
        expect_failure(scan_module, LIBRARY, helper.replace("trivial", token))
    expect_failure(scan_module, LIBRARY, sample.removeprefix("module\n"))
    graph = {LIBRARY: {"MarkedGaps.Main"}, "MarkedGaps.Main": {"Mathlib"}, SOLUTION: {LIBRARY},
             CHALLENGE: {"Mathlib"}, "PrintAxioms": {LIBRARY}}
    check_modules(graph)
    expect_failure(check_modules, {**graph, "MarkedGaps.Unused": set()})
    expect_failure(check_modules, {**graph, SOLUTION: {LIBRARY, CHALLENGE}})
    expect_failure(check_modules, {**graph, LIBRARY: {"MarkedGaps.Missing"}})


def test_metadata():
    config = dict(theorem_names=list(THEOREMS), definition_names=[], challenge_module=CHALLENGE,
                  solution_module=SOLUTION, permitted_axioms=sorted(PERMITTED))
    check_comparator(config)
    expect_failure(check_comparator, dict(config, theorem_names=[*THEOREMS, "MarkedGaps.extra"]))
    expect_failure(check_comparator, dict(config, permitted_axioms=["sorryAx"]))
    table = "\t".join(HEADER) + "\n"
    table += "".join(f"Result\t{name}\tPROVED\tMain\tyes\n" for name in THEOREMS)
    table += "Lemma\tA.first; A.second\tPROVED\tSupport\tno\nNote\t\tOPEN\tScope\tno\n"
    locations, mapped, unmapped = read_claims(io.StringIO(table))
    if (len(locations), mapped, unmapped) != (5, 4, 1) or locations["A.first"] != {5}:
        raise ValueError("Self-test: incorrect claim-map counts")
    for broken in (table.replace("paper", "title"), table.replace("yes", "no", 1),
                   table.replace("no", "yes", 1), table.replace("A.first", "bad name")):
        expect_failure(read_claims, io.StringIO(broken))


def test_reports():
    name = THEOREMS[0]
    probe_text = f"'{name}' depends on axioms: [propext,\n Quot.sound]"
    if parse_reports([name], probe_text) != {name: ["Quot.sound", "propext"]}:
        raise ValueError("Self-test: wrapped axiom report failed")
    empty = f"'{name}' does not depend on any axioms"
    if parse_reports([name], empty) != {name: []}:
        raise ValueError("Self-test: axiom-free report failed")
    for broken in ("", probe_text.replace("propext", "sorryAx"), probe_text + "\n" + probe_text,
                   probe_text + "\n" + empty.replace(name, THEOREMS[1])):
        expect_failure(parse_reports, [name], broken)


def self_test():
    test_sources()
    test_metadata()
    test_reports()
    print("PASS Source, import, challenge, comparator, claim-map and axiom report tests.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--scan", action="store_true", help="check sources and metadata without Lean")
    modes.add_argument("--markdown", action="store_true", help="print the verified audit as Markdown")
    modes.add_argument("--test", action="store_true", help="run self-tests in memory without Lean")
    args = parser.parse_args()
    if args.test:
        self_test()
        return
    check_comparator(json.loads(read_text("comparator.json")))
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8-sig", newline="") as stream:
        locations, mapped, unmapped = read_claims(stream)
    scan_sources()
    if args.scan:
        print("PASS Source scan, comparator and claim-map format.")
        return
    reports = probe(sorted(locations))
    if args.markdown:
        sys.stdout.write(markdown(reports, locations, mapped, unmapped))
        return
    print(f"Audited {len(locations)} distinct declarations across {mapped} mapped rows ({unmapped} unmapped).")
    print("PASS All audited declarations use only permitted Lean axioms.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, csv.Error, subprocess.CalledProcessError) as error:
        sys.exit(f"Audit failed: {error}")
