-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Sec2CertCore

@[expose] public section
noncomputable section
namespace ThreePeriodsSeven.CertCore.R5_0

def c_0 : Cert := (.tightenOrd (.cutLo 1 0 47875 (.cutLo 1 1 47875 (.cutLo 1 2 47875 (.cutLo 2 3 47875 (.cutLo 2 4 47875 (.cutLo 4 5 47875 (.detBoundLo 0 98627 (.detBoundLo 1 98627 (.detBoundLo 2 98627 (.detBoundLo 3 98627 (.detBoundLo 4 98627 (.detBoundLo 5 98627 (.sampConst [(0,670820),(1,670820),(3,670820),(7,670820)]))))))))))))))
private theorem ok_0 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨0,0,0,0,0,0,137500,275000,275000,275000,275000,275000⟩ c_0 = true := rfl

def cert : Cert := c_0
theorem ok : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨0,0,0,0,0,0,137500,275000,275000,275000,275000,275000⟩ cert = true := ok_0

end ThreePeriodsSeven.CertCore.R5_0
