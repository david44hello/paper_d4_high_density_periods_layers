-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Sec2CertCore
public import ThreePeriodsSeven.Cert.R5_0
public import ThreePeriodsSeven.Cert.R5_1
public import ThreePeriodsSeven.Cert.R5_2
public import ThreePeriodsSeven.Cert.R5_3
public import ThreePeriodsSeven.Cert.R5_4
public import ThreePeriodsSeven.Cert.R5_5
public import ThreePeriodsSeven.Cert.R5_6
public import ThreePeriodsSeven.Cert.R5_7
public import ThreePeriodsSeven.Cert.R5_8
public import ThreePeriodsSeven.Cert.R5_9
public import ThreePeriodsSeven.Cert.R5_10
public import ThreePeriodsSeven.Cert.R5_11
public import ThreePeriodsSeven.Cert.R5_12
public import ThreePeriodsSeven.Cert.R5_13

@[expose] public section
noncomputable section
namespace ThreePeriodsSeven.CertCore

def a_27 : Cert := (.split 1 137500 R5_1.cert R5_2.cert)
private theorem aok_27 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨137500,0,0,0,0,0,275000,275000,275000,275000,275000,275000⟩ a_27 = true :=
  (checkCert_split rfl rfl R5_1.ok R5_2.ok)

def a_28 : Cert := (.tightenOrd (.split 0 137500 R5_0.cert a_27))
private theorem aok_28 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨0,0,0,0,0,0,275000,550000,550000,550000,550000,550000⟩ a_28 = true :=
  (checkCert_tightenOrd rfl (checkCert_split rfl rfl R5_0.ok aok_27))

def a_29 : Cert := (.split 2 137500 R5_4.cert R5_5.cert)
private theorem aok_29 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨275000,137500,0,0,0,0,412500,275000,275000,275000,275000,275000⟩ a_29 = true :=
  (checkCert_split rfl rfl R5_4.ok R5_5.ok)

def a_30 : Cert := (.split 1 137500 R5_3.cert a_29)
private theorem aok_30 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨275000,0,0,0,0,0,412500,275000,275000,275000,275000,275000⟩ a_30 = true :=
  (checkCert_split rfl rfl R5_3.ok aok_29)

def a_31 : Cert := (.tightenOrd (.cutLo 4 5 47875 (.split 5 161437 R5_6.cert R5_7.cert)))
private theorem aok_31 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨412500,0,0,0,0,0,550000,137500,275000,275000,275000,275000⟩ a_31 = true :=
  (checkCert_tightenOrd rfl (checkCert_cutLo rfl rfl (checkCert_split rfl rfl R5_6.ok R5_7.ok)))

def a_32 : Cert := (.split 4 137500 R5_8.cert R5_9.cert)
private theorem aok_32 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨412500,137500,0,0,0,0,550000,275000,137500,137500,275000,275000⟩ a_32 = true :=
  (checkCert_split rfl rfl R5_8.ok R5_9.ok)

def a_33 : Cert := (.split 3 137500 a_32 R5_10.cert)
private theorem aok_33 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨412500,137500,0,0,0,0,550000,275000,137500,275000,275000,275000⟩ a_33 = true :=
  (checkCert_split rfl rfl aok_32 R5_10.ok)

def a_34 : Cert := (.split 2 137500 a_33 R5_11.cert)
private theorem aok_34 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨412500,137500,0,0,0,0,550000,275000,275000,275000,275000,275000⟩ a_34 = true :=
  (checkCert_split rfl rfl aok_33 R5_11.ok)

def a_35 : Cert := (.split 1 137500 a_31 a_34)
private theorem aok_35 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨412500,0,0,0,0,0,550000,275000,275000,275000,275000,275000⟩ a_35 = true :=
  (checkCert_split rfl rfl aok_31 aok_34)

def a_36 : Cert := (.split 0 412500 a_30 a_35)
private theorem aok_36 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨275000,0,0,0,0,0,550000,275000,275000,275000,275000,275000⟩ a_36 = true :=
  (checkCert_split rfl rfl aok_30 aok_35)

def a_37 : Cert := (.tightenOrd (.split 5 275000 a_36 R5_12.cert))
private theorem aok_37 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨275000,0,0,0,0,0,550000,275000,550000,550000,550000,550000⟩ a_37 = true :=
  (checkCert_tightenOrd rfl (checkCert_split rfl rfl aok_36 R5_12.ok))

def a_38 : Cert := (.split 1 275000 a_37 R5_13.cert)
private theorem aok_38 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨275000,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ a_38 = true :=
  (checkCert_split rfl rfl aok_37 R5_13.ok)

def a_39 : Cert := (.split 0 275000 a_28 a_38)
private theorem aok_39 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ a_39 = true :=
  (checkCert_split rfl rfl aok_28 aok_38)

def certRange5 : Cert := a_39
theorem certRange5_ok : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ certRange5 = true := aok_39

end ThreePeriodsSeven.CertCore
