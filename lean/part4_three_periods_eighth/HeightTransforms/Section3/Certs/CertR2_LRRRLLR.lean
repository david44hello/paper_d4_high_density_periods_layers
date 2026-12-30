-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R2_LRRRLLR : Box := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 365000 }

def cert_R2_LRRRLLR : Cert := (.node (.node (.node (.node (.tri 2 3 7 811973 656639 698185 698185) (.node (.tri 2 3 7 783374 656639 664708 664708) (.tri 2 3 7 790472 592533 634889 632859))) (.node (.tri 2 3 7 786461 630171 666793 713925) (.tri 2 3 7 797206 669698 685874 728502))) (.node (.tri 2 3 7 786461 630171 713925 666793) (.tri 2 3 7 797206 665908 728502 682174))) (.node (.tri 2 3 7 733911 665020 665020 665020) (.tri 2 3 7 801406 673079 727315 688414)))

theorem verify_R2_LRRRLLR : verifyCert 36982248520710059 2750 box_R2_LRRRLLR cert_R2_LRRRLLR = true := by decide

end HeightTransforms.Section3
