-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R3_LRRRR : Box := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 182500, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }

def cert_R3_LRRRR : Cert := (.node (.node (.node (.tri 7 2 6 798975 706573 640497 674344) (.tri 7 2 6 802522 674344 644916 710581)) (.node (.node (.tri 7 2 6 834433 686317 650022 703737) (.tri 7 2 6 836602 664871 648942 723064)) (.tri 7 2 6 838042 673608 631770 673608))) (.tri 7 2 6 844502 618909 585375 688731))

theorem verify_R3_LRRRR : verifyCert 33057851239669421 2829 box_R3_LRRRR cert_R3_LRRRR = true := by decide

end HeightTransforms.Section3
