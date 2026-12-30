-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R3_RR : Box := { l0 := 365000, l1 := 365000, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }

def cert_R3_RR : Cert := (.node (.node (.node (.node (.node (.node (.node (.node (.node .discard (.node .discard .discard)) .discard) (.node (.node .discard .discard) .discard)) (.node (.node (.node (.node .discard .discard) .discard) .discard) .discard)) (.node (.node (.node (.tri 7 2 7 849127 570035 849127 632116) (.node .discard .discard)) .discard) .discard)) (.node (.node (.node (.node (.node .discard .discard) .discard) (.node .discard .discard)) .discard) .discard)) (.tri 7 7 14 924194 924194 924194 645402)) (.node (.node (.node (.node (.node (.node .discard .discard) .discard) (.node .discard .discard)) (.node (.node (.node .discard .discard) .discard) .discard)) .discard) .discard)) .discard)

theorem verify_R3_RR : verifyCert 33057851239669421 2829 box_R3_RR cert_R3_RR = true := by decide

end HeightTransforms.Section3
