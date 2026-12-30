-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Sec2CertCore

@[expose] public section
noncomputable section
namespace ThreePeriodsSeven.CertCore.R5_10

def c_0 : Cert := (.detBoundHi 4 270423 (.detBoundHi 5 270423 (.split 4 135211 ((.cutLo 7 5 50164 (.split 5 160293 ((.cutLo 7 2 27371 (.cutLo 7 4 25082 (.split 0 481250 ((.split 1 206250 ((.tightenOrd (.split 2 82435 ((.cutLo 7 4 80147 (.cutLo 7 5 105229 (.detBoundHi 0 420752 (.detBoundHi 1 142014 (.detBoundHi 2 29982 (.detBoundHi 3 142220 (.detBoundHi 4 83019 (.detBoundHi 5 108204 (.tightenOrd (.cut 7))))))))))) ((.detBoundHi 4 85498 (.detBoundHi 5 108455 (.cutLo 7 2 128922 (.cutLo 7 4 76920 (.cutLo 7 5 99877 .detHi))))))))) ((.detBoundHi 2 106955 (.detBoundHi 4 103033 (.detBoundHi 5 132202 (.cutLo 7 2 87640 (.cutLo 7 4 83718 (.cutLo 7 5 112887 .detHi))))))))) ((.detBoundHi 2 124074 (.detBoundHi 4 121409 (.detBoundHi 5 150042 (.cutLo 7 2 51424 (.cutLo 7 4 48759 (.cutLo 7 5 77392 (.detBoundHi 0 538676 (.detBoundHi 1 165476 (.detBoundHi 2 66446 (.detBoundHi 3 165426 (.detBoundHi 4 63716 (.detBoundHi 5 92454 (.cut 7)))))))))))))))))) ((.detBoundHi 2 66098 (.detBoundHi 4 66098 (.cutLo 7 5 190679 (.detBoundHi 1 238131 (.detBoundHi 2 44489 (.detBoundHi 3 238131 (.detBoundHi 4 44489 (.cutLo 7 2 7963 (.cutLo 7 4 7963 (.cutLo 7 5 233897 (.detBoundHi 0 421408 (.detBoundHi 1 142131 (.detBoundHi 2 10398 (.detBoundHi 3 142131 (.detBoundHi 4 10398 (.detBoundHi 5 238467 (.sampConst [(0,690848),(1,136445),(3,627763),(11,690848),(13,136445),(14,627763)]))))))))))))))))))))) ((.detBoundHi 2 105555 (.detBoundHi 5 86568 (.split 0 481250 ((.split 1 206250 ((.tightenOrd (.cutLo 7 2 30057 (.cutLo 7 5 11070 (.detBoundHi 2 88115 (.detBoundHi 4 205147 (.detBoundHi 5 56308 (.cutLo 7 2 61420 (.cutLo 7 4 178452 (.cutLo 7 5 29613 (.tightenOrd .detHi))))))))))) ((.detBoundHi 2 59001 (.detBoundHi 4 210329 (.detBoundHi 5 50358 (.cut 7))))))) ((.detBoundHi 2 81398 (.detBoundHi 4 236620 (.detBoundHi 5 65293 (.cutLo 7 2 20962 (.cutLo 7 4 176184 (.cutLo 7 5 4857 (.tightenOrd .detHi)))))))))))))))
private theorem ok_0 : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨412500,137500,0,137500,0,0,550000,275000,137500,275000,275000,275000⟩ c_0 = true := rfl

def cert : Cert := c_0
theorem ok : checkCert 2645752 322875 35788680154990753 35714267114785196 ⟨412500,137500,0,137500,0,0,550000,275000,137500,275000,275000,275000⟩ cert = true := ok_0

end ThreePeriodsSeven.CertCore.R5_10
