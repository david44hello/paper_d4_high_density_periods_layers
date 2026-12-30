-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R3_RLR : Box := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 365000, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 730000 }

def cert_R3_RLR : Cert := (.node (.node (.node (.node .discard (.node (.node (.node (.tri 3 1 3 820638 598036 820638 635059) (.tri 3 1 3 866157 677840 866157 677840)) (.node (.node (.tri 3 1 3 808048 635037 808048 654537) (.tri 3 1 3 866723 697339 866723 666090)) (.node (.node .discard .discard) (.tri 3 1 3 905933 701721 905933 701721)))) (.node (.node (.tri 3 3 7 800749 800749 625723 654537) (.tri 3 1 3 851794 630412 851794 711957)) (.node (.tri 3 3 7 798177 798177 638685 638685) (.tri 3 1 3 905933 646770 905933 753360))))) (.node (.node .discard (.node (.node (.node (.node (.tri 3 3 7 808103 808103 653104 636582) .discard) .discard) (.tri 3 3 7 845140 845140 635075 631221)) (.node .discard .discard))) (.node .discard (.node (.node .discard .discard) (.tri 3 1 3 912943 582335 912943 631942))))) (.node (.node (.node (.node (.node (.node (.tri 3 1 3 831759 597474 831759 716657) (.tri 3 1 3 821687 613415 821687 691115)) (.node (.tri 3 3 7 820024 820024 703004 597474) .discard)) (.node (.tri 3 1 3 810462 610208 810462 680621) .discard)) (.node (.tri 3 3 7 810462 810462 680621 610208) .discard)) (.node (.node (.node (.node .discard .discard) (.tri 3 1 3 867024 604698 867024 751546)) (.tri 3 1 3 847256 584680 847256 762207)) .discard)) (.node (.node (.node (.node .discard .discard) .discard) .discard) .discard))) (.node (.node (.node (.node .discard (.node (.node (.node .discard .discard) .discard) .discard)) (.node .discard .discard)) (.node (.node .discard .discard) (.node .discard .discard))) (.node (.node .discard .discard) (.node (.node .discard .discard) .discard))))

theorem verify_R3_RLR : verifyCert 33057851239669421 2829 box_R3_RLR cert_R3_RLR = true := by decide

end HeightTransforms.Section3
