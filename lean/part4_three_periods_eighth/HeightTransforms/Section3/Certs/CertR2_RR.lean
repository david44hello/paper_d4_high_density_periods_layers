-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R2_RR : Box := { l0 := 365000, l1 := 365000, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }

def cert_R2_RR : Cert := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.tri 7 2 7 806553 636359 806553 577126) .discard) .discard) (.node (.node (.node (.tri 7 3 7 806553 578557 806553 635059) .discard) (.tri 7 3 7 839070 562557 839070 592059)) (.node (.node (.tri 7 2 7 803628 636359 803628 573030) .discard) (.tri 7 2 7 836435 590526 836435 557168)))) (.node .discard .discard)) (.node (.node (.node .discard (.node .discard .discard)) (.node .discard .discard)) (.node (.node .discard .discard) (.tri 7 2 7 939015 637148 939015 603884)))) (.node (.node (.node (.node (.node .discard .discard) (.node (.tri 7 2 7 851624 757131 851624 565666) .discard)) (.node (.node (.tri 7 3 7 830616 692836 830616 550895) (.node (.tri 7 2 7 833886 762596 833886 547160) .discard)) .discard)) .discard) (.tri 7 3 7 862819 696198 862819 573785))) (.node (.node (.node (.node (.node .discard .discard) (.node (.tri 7 2 7 848806 614228 848806 694766) .discard)) (.node (.node (.tri 7 2 7 830039 550175 830039 690973) (.node (.tri 7 2 7 833546 561039 833546 751499) .discard)) .discard)) .discard) (.node .discard .discard))) (.node (.node (.node (.node (.node (.node (.node (.tri 7 2 7 835774 716912 835774 539733) (.tri 7 2 7 843305 736728 843305 540083)) .discard) (.node .discard .discard)) (.node (.node (.tri 7 2 7 827372 688801 827372 576018) .discard) .discard)) (.node (.node (.node (.node (.node (.tri 7 2 7 837458 753550 837458 554681) (.tri 7 2 7 840288 744801 840288 580829)) (.tri 7 2 7 838722 729026 838722 538416)) .discard) (.node (.node (.tri 7 2 7 835516 751851 835516 552302) (.tri 7 2 7 838229 768394 838229 559318)) .discard)) .discard)) .discard) (.node .discard .discard))) (.node .discard .discard)) (.node (.node (.node (.node (.node .discard .discard) .discard) (.tri 7 2 7 905722 633900 905722 523996)) .discard) (.tri 7 2 7 930628 559430 930628 517629))) .discard)

theorem verify_R2_RR : verifyCert 36982248520710059 2750 box_R2_RR cert_R2_RR = true := by decide

end HeightTransforms.Section3
