-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R3_LRRRLLR : Box := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 365000 }

def cert_R3_LRRRLLR : Cert := (.node (.node (.node (.tri 2 3 7 808899 630590 664942 664942) (.node (.tri 2 3 7 811027 665856 694398 729639) (.tri 2 3 7 818673 693031 706018 738644))) (.node (.tri 2 3 7 811027 665856 729639 694398) (.tri 2 3 7 818673 690432 738644 703467))) (.node (.tri 2 3 7 769798 692336 691416 691416) (.tri 2 3 7 822267 696712 739352 708796)))

theorem verify_R3_LRRRLLR : verifyCert 33057851239669421 2829 box_R3_LRRRLLR cert_R3_LRRRLLR = true := by decide

end HeightTransforms.Section3
