-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Sec2CertCore
public import ThreePeriodsSeven.Cert.R3_0
public import ThreePeriodsSeven.Cert.R3_1
public import ThreePeriodsSeven.Cert.R3_2
public import ThreePeriodsSeven.Cert.R3_3
public import ThreePeriodsSeven.Cert.R3_4
public import ThreePeriodsSeven.Cert.R3_5
public import ThreePeriodsSeven.Cert.R3_6
public import ThreePeriodsSeven.Cert.R3_7
public import ThreePeriodsSeven.Cert.R3_8

@[expose] public section
noncomputable section
namespace ThreePeriodsSeven.CertCore

def a_11 : Cert := (.split 2 137500 R3_2.cert R3_3.cert)
private theorem aok_11 : checkCert 2638000 329239 36281179138321996 35924474683591596 ⟨275000,137500,0,0,0,0,412500,275000,275000,275000,275000,275000⟩ a_11 = true :=
  (checkCert_split rfl rfl R3_2.ok R3_3.ok)

def a_12 : Cert := (.split 1 137500 R3_1.cert a_11)
private theorem aok_12 : checkCert 2638000 329239 36281179138321996 35924474683591596 ⟨275000,0,0,0,0,0,412500,275000,275000,275000,275000,275000⟩ a_12 = true :=
  (checkCert_split rfl rfl R3_1.ok aok_11)

def a_13 : Cert := (.split 2 137500 R3_5.cert R3_6.cert)
private theorem aok_13 : checkCert 2638000 329239 36281179138321996 35924474683591596 ⟨412500,137500,0,0,0,0,550000,275000,275000,275000,275000,275000⟩ a_13 = true :=
  (checkCert_split rfl rfl R3_5.ok R3_6.ok)

def a_14 : Cert := (.split 1 137500 R3_4.cert a_13)
private theorem aok_14 : checkCert 2638000 329239 36281179138321996 35924474683591596 ⟨412500,0,0,0,0,0,550000,275000,275000,275000,275000,275000⟩ a_14 = true :=
  (checkCert_split rfl rfl R3_4.ok aok_13)

def a_15 : Cert := (.split 0 412500 a_12 a_14)
private theorem aok_15 : checkCert 2638000 329239 36281179138321996 35924474683591596 ⟨275000,0,0,0,0,0,550000,275000,275000,275000,275000,275000⟩ a_15 = true :=
  (checkCert_split rfl rfl aok_12 aok_14)

def a_16 : Cert := (.tightenOrd (.split 5 275000 a_15 R3_7.cert))
private theorem aok_16 : checkCert 2638000 329239 36281179138321996 35924474683591596 ⟨275000,0,0,0,0,0,550000,275000,550000,550000,550000,550000⟩ a_16 = true :=
  (checkCert_tightenOrd rfl (checkCert_split rfl rfl aok_15 R3_7.ok))

def a_17 : Cert := (.split 1 275000 a_16 R3_8.cert)
private theorem aok_17 : checkCert 2638000 329239 36281179138321996 35924474683591596 ⟨275000,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ a_17 = true :=
  (checkCert_split rfl rfl aok_16 R3_8.ok)

def a_18 : Cert := (.split 0 275000 R3_0.cert a_17)
private theorem aok_18 : checkCert 2638000 329239 36281179138321996 35924474683591596 ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ a_18 = true :=
  (checkCert_split rfl rfl R3_0.ok aok_17)

def certRange3 : Cert := a_18
theorem certRange3_ok : checkCert 2638000 329239 36281179138321996 35924474683591596 ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ certRange3 = true := aok_18

end ThreePeriodsSeven.CertCore
