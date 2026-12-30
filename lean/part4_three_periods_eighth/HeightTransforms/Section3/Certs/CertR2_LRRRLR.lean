-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R2_LRRRLR : Box := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 365000, h5 := 365000 }

def cert_R2_LRRRLR : Cert := (.node (.node (.node (.node (.tri 4 2 7 811973 698185 698185 656639) (.node (.tri 4 2 7 811973 664708 698185 620927) (.tri 4 2 7 790472 632859 634889 592533))) (.node (.tri 4 2 7 782178 704451 656639 619417) (.tri 4 2 7 823067 696929 694561 635366))) (.node (.tri 4 2 7 782178 656639 704451 619417) (.tri 4 2 7 817551 647023 729575 628204))) (.node (.node (.tri 4 2 7 805009 622241 693822 573293) (.tri 4 2 7 857485 630099 743170 613846)) (.tri 4 2 7 816484 615462 698355 593463)))

theorem verify_R2_LRRRLR : verifyCert 36982248520710059 2750 box_R2_LRRRLR cert_R2_LRRRLR = true := by decide

end HeightTransforms.Section3
