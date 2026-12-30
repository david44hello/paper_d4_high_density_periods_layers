-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R2_LRRRR : Box := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 182500, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }

def cert_R2_LRRRR : Cert := (.node (.node (.node (.node (.tri 7 2 6 811973 698185 656639 698185) (.node (.tri 7 2 6 811973 664708 620927 698185) (.node (.node (.tri 7 2 6 812105 664708 583031 664708) (.tri 7 2 6 820359 686499 631515 686499)) .discard))) (.node (.tri 7 2 6 782178 704451 619417 656639) (.tri 7 2 6 823067 689562 623465 676180))) (.node (.tri 7 2 6 782178 656639 619417 704451) (.tri 7 2 6 817551 638887 619821 715091))) (.node (.node (.node (.tri 7 2 6 813464 629835 585106 710340) (.tri 7 2 6 832683 627255 600843 674991)) (.tri 7 2 6 844850 604494 570848 688727)) .discard))

theorem verify_R2_LRRRR : verifyCert 36982248520710059 2750 box_R2_LRRRR cert_R2_LRRRR = true := by decide

end HeightTransforms.Section3
