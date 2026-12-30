-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Sec2CertCore
public import ThreePeriodsSeven.Cert.R1_0
public import ThreePeriodsSeven.Cert.R1_1
public import ThreePeriodsSeven.Cert.R1_2
public import ThreePeriodsSeven.Cert.R1_3
public import ThreePeriodsSeven.Cert.R1_4
public import ThreePeriodsSeven.Cert.R1_5

@[expose] public section
noncomputable section
namespace ThreePeriodsSeven.CertCore

def a_0 : Cert := (.split 1 137500 R1_1.cert R1_2.cert)
private theorem aok_0 : checkCert 2600000 360000 38446751249519416 36982248520710059 ⟨275000,0,0,0,0,0,412500,275000,275000,275000,275000,275000⟩ a_0 = true :=
  (checkCert_split rfl rfl R1_1.ok R1_2.ok)

def a_1 : Cert := (.split 0 412500 a_0 R1_3.cert)
private theorem aok_1 : checkCert 2600000 360000 38446751249519416 36982248520710059 ⟨275000,0,0,0,0,0,550000,275000,275000,275000,275000,275000⟩ a_1 = true :=
  (checkCert_split rfl rfl aok_0 R1_3.ok)

def a_2 : Cert := (.tightenOrd (.split 5 275000 a_1 R1_4.cert))
private theorem aok_2 : checkCert 2600000 360000 38446751249519416 36982248520710059 ⟨275000,0,0,0,0,0,550000,275000,550000,550000,550000,550000⟩ a_2 = true :=
  (checkCert_tightenOrd rfl (checkCert_split rfl rfl aok_1 R1_4.ok))

def a_3 : Cert := (.split 1 275000 a_2 R1_5.cert)
private theorem aok_3 : checkCert 2600000 360000 38446751249519416 36982248520710059 ⟨275000,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ a_3 = true :=
  (checkCert_split rfl rfl aok_2 R1_5.ok)

def a_4 : Cert := (.split 0 275000 R1_0.cert a_3)
private theorem aok_4 : checkCert 2600000 360000 38446751249519416 36982248520710059 ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ a_4 = true :=
  (checkCert_split rfl rfl R1_0.ok aok_3)

def certRange1 : Cert := a_4
theorem certRange1_ok : checkCert 2600000 360000 38446751249519416 36982248520710059 ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ certRange1 = true := aok_4

end ThreePeriodsSeven.CertCore
