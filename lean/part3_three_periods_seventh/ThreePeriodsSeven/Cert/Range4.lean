-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Sec2CertCore
public import ThreePeriodsSeven.Cert.R4_0
public import ThreePeriodsSeven.Cert.R4_1
public import ThreePeriodsSeven.Cert.R4_2
public import ThreePeriodsSeven.Cert.R4_3
public import ThreePeriodsSeven.Cert.R4_4
public import ThreePeriodsSeven.Cert.R4_5
public import ThreePeriodsSeven.Cert.R4_6
public import ThreePeriodsSeven.Cert.R4_7
public import ThreePeriodsSeven.Cert.R4_8

@[expose] public section
noncomputable section
namespace ThreePeriodsSeven.CertCore

def a_19 : Cert := (.split 2 137500 R4_2.cert R4_3.cert)
private theorem aok_19 : checkCert 2643000 325137 35924474683591597 35788680154990752 ⟨275000,137500,0,0,0,0,412500,275000,275000,275000,275000,275000⟩ a_19 = true :=
  (checkCert_split rfl rfl R4_2.ok R4_3.ok)

def a_20 : Cert := (.split 1 137500 R4_1.cert a_19)
private theorem aok_20 : checkCert 2643000 325137 35924474683591597 35788680154990752 ⟨275000,0,0,0,0,0,412500,275000,275000,275000,275000,275000⟩ a_20 = true :=
  (checkCert_split rfl rfl R4_1.ok aok_19)

def a_21 : Cert := (.split 2 137500 R4_5.cert R4_6.cert)
private theorem aok_21 : checkCert 2643000 325137 35924474683591597 35788680154990752 ⟨412500,137500,0,0,0,0,550000,275000,275000,275000,275000,275000⟩ a_21 = true :=
  (checkCert_split rfl rfl R4_5.ok R4_6.ok)

def a_22 : Cert := (.split 1 137500 R4_4.cert a_21)
private theorem aok_22 : checkCert 2643000 325137 35924474683591597 35788680154990752 ⟨412500,0,0,0,0,0,550000,275000,275000,275000,275000,275000⟩ a_22 = true :=
  (checkCert_split rfl rfl R4_4.ok aok_21)

def a_23 : Cert := (.split 0 412500 a_20 a_22)
private theorem aok_23 : checkCert 2643000 325137 35924474683591597 35788680154990752 ⟨275000,0,0,0,0,0,550000,275000,275000,275000,275000,275000⟩ a_23 = true :=
  (checkCert_split rfl rfl aok_20 aok_22)

def a_24 : Cert := (.tightenOrd (.split 5 275000 a_23 R4_7.cert))
private theorem aok_24 : checkCert 2643000 325137 35924474683591597 35788680154990752 ⟨275000,0,0,0,0,0,550000,275000,550000,550000,550000,550000⟩ a_24 = true :=
  (checkCert_tightenOrd rfl (checkCert_split rfl rfl aok_23 R4_7.ok))

def a_25 : Cert := (.split 1 275000 a_24 R4_8.cert)
private theorem aok_25 : checkCert 2643000 325137 35924474683591597 35788680154990752 ⟨275000,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ a_25 = true :=
  (checkCert_split rfl rfl aok_24 R4_8.ok)

def a_26 : Cert := (.split 0 275000 R4_0.cert a_25)
private theorem aok_26 : checkCert 2643000 325137 35924474683591597 35788680154990752 ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ a_26 = true :=
  (checkCert_split rfl rfl R4_0.ok aok_25)

def certRange4 : Cert := a_26
theorem certRange4_ok : checkCert 2643000 325137 35924474683591597 35788680154990752 ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ certRange4 = true := aok_26

end ThreePeriodsSeven.CertCore
