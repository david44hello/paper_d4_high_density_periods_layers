-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Sec2CertCore
public import ThreePeriodsSeven.Cert.R0_0

@[expose] public section
noncomputable section
namespace ThreePeriodsSeven.CertCore

def certRange0 : Cert := R0_0.cert
theorem certRange0_ok : checkCert 2550000 399375 40000000000000000 38446751249519415 ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ certRange0 = true := R0_0.ok

end ThreePeriodsSeven.CertCore
