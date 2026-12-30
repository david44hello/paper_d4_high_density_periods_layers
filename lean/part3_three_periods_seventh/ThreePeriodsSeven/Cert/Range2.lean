-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Sec2CertCore
public import ThreePeriodsSeven.Cert.R2_0
public import ThreePeriodsSeven.Cert.R2_1
public import ThreePeriodsSeven.Cert.R2_2
public import ThreePeriodsSeven.Cert.R2_3
public import ThreePeriodsSeven.Cert.R2_4
public import ThreePeriodsSeven.Cert.R2_5
public import ThreePeriodsSeven.Cert.R2_6

@[expose] public section
noncomputable section
namespace ThreePeriodsSeven.CertCore

def a_5 : Cert := (.split 2 137500 R2_2.cert R2_3.cert)
private theorem aok_5 : checkCert 2625000 339843 36982248520710060 36281179138321995 ⟨275000,137500,0,0,0,0,412500,275000,275000,275000,275000,275000⟩ a_5 = true :=
  (checkCert_split rfl rfl R2_2.ok R2_3.ok)

def a_6 : Cert := (.split 1 137500 R2_1.cert a_5)
private theorem aok_6 : checkCert 2625000 339843 36982248520710060 36281179138321995 ⟨275000,0,0,0,0,0,412500,275000,275000,275000,275000,275000⟩ a_6 = true :=
  (checkCert_split rfl rfl R2_1.ok aok_5)

def a_7 : Cert := (.split 0 412500 a_6 R2_4.cert)
private theorem aok_7 : checkCert 2625000 339843 36982248520710060 36281179138321995 ⟨275000,0,0,0,0,0,550000,275000,275000,275000,275000,275000⟩ a_7 = true :=
  (checkCert_split rfl rfl aok_6 R2_4.ok)

def a_8 : Cert := (.tightenOrd (.split 5 275000 a_7 R2_5.cert))
private theorem aok_8 : checkCert 2625000 339843 36982248520710060 36281179138321995 ⟨275000,0,0,0,0,0,550000,275000,550000,550000,550000,550000⟩ a_8 = true :=
  (checkCert_tightenOrd rfl (checkCert_split rfl rfl aok_7 R2_5.ok))

def a_9 : Cert := (.split 1 275000 a_8 R2_6.cert)
private theorem aok_9 : checkCert 2625000 339843 36982248520710060 36281179138321995 ⟨275000,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ a_9 = true :=
  (checkCert_split rfl rfl aok_8 R2_6.ok)

def a_10 : Cert := (.split 0 275000 R2_0.cert a_9)
private theorem aok_10 : checkCert 2625000 339843 36982248520710060 36281179138321995 ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ a_10 = true :=
  (checkCert_split rfl rfl R2_0.ok aok_9)

def certRange2 : Cert := a_10
theorem certRange2_ok : checkCert 2625000 339843 36982248520710060 36281179138321995 ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ certRange2 = true := aok_10

end ThreePeriodsSeven.CertCore
