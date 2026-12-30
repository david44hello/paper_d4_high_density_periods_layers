-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R1_RLR : Box := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 365000, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 730000 }

def cert_R1_RLR : Cert := (.node (.node (.node (.node (.tri 3 1 3 828927 622342 828927 622342) (.node (.node (.node (.tri 3 1 3 780320 555958 780320 622342) (.node (.tri 3 1 3 728477 595579 728477 595579) (.tri 3 1 3 768684 582398 768684 582398))) (.node (.tri 3 1 3 725391 595579 725391 591800) (.tri 3 1 3 747307 568316 747307 568316))) (.node (.tri 3 3 7 722292 722292 591800 591800) (.tri 3 3 7 747577 747577 568494 568494)))) (.node (.node .discard (.node (.node (.tri 3 3 7 758335 758335 590517 560232) (.tri 3 3 7 773302 773302 589392 581474)) (.node (.tri 3 1 3 770905 540725 770905 546041) (.tri 3 1 3 809775 526907 809775 532076)))) (.node .discard (.node (.node (.tri 3 1 3 814749 493941 814749 569945) (.tri 3 1 3 872827 577246 872827 604749)) (.tri 3 1 3 872827 522630 872827 660682))))) (.node (.node (.node (.node (.node (.tri 3 1 3 756042 547687 756042 671109) (.node (.tri 3 3 7 767198 767198 683653 547687) (.node (.tri 3 1 3 802137 541707 802137 661421) (.tri 3 1 3 817853 523538 817853 694472)))) (.node (.tri 3 1 3 764624 566826 764624 664912) (.tri 3 1 3 816046 566241 816046 657876))) (.node (.tri 3 3 7 764624 764624 664912 566826) (.tri 3 1 3 820750 514151 820750 704826))) (.node (.node (.node (.tri 3 1 3 787777 540185 787777 712421) (.tri 3 1 3 801950 519988 801950 742621)) (.node (.tri 3 1 3 791695 526269 791695 757757) (.tri 3 1 3 820441 532041 820441 754192))) (.tri 3 3 7 805081 805081 722033 511507))) (.node (.node (.node (.node (.tri 3 3 7 779770 779770 686065 562233) (.tri 3 1 3 813199 496913 813199 640797)) (.tri 3 3 7 807330 807330 673138 534945)) (.tri 3 3 7 814655 814655 705123 517691)) .discard))) (.node (.node (.node (.node (.tri 3 3 7 763431 763431 578933 578933) (.node .discard (.node .discard .discard))) (.node (.tri 3 3 7 763431 763431 578933 578933) (.node .discard (.tri 3 3 7 882130 882130 604909 563239)))) (.node (.node (.node (.tri 3 3 7 777295 777295 626087 547452) (.tri 3 3 7 861856 861856 741423 598766)) .discard) (.node (.tri 3 3 7 896635 896635 764496 660760) .discard))) (.node (.node .discard .discard) (.node (.node .discard .discard) (.node .discard .discard)))))

theorem verify_R1_RLR : verifyCert 41683333052665557 2600 box_R1_RLR cert_R1_RLR = true := by decide

end HeightTransforms.Section3
