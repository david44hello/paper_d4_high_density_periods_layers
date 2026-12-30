-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R3_LRRRLR : Box := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 365000, h5 := 365000 }

def cert_R3_LRRRLR : Cert := (.node (.node (.node (.tri 4 2 7 798975 706573 674344 640497) (.tri 4 2 7 802522 674344 710581 644916)) (.node (.node (.tri 4 2 7 827116 682614 698683 640602) (.tri 4 2 7 829575 662120 720966 643774)) (.tri 4 2 7 814339 665119 682803 641587))) (.node .discard .discard))

theorem verify_R3_LRRRLR : verifyCert 33057851239669421 2829 box_R3_LRRRLR cert_R3_LRRRLR = true := by decide

end HeightTransforms.Section3
