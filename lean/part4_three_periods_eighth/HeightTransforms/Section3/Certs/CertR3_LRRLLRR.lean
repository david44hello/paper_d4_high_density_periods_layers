-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R3_LRRLLRR : Box := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 182500, l5 := 135007, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 270014 }

def cert_R3_LRRLLRR : Cert := (.node (.node (.node (.node (.node (.node (.tri 4 1 5 742404 703652 702113 742404) (.node (.tri 7 1 3 740252 724035 682661 703652) (.tri 4 1 5 730049 703652 689037 730049))) (.node (.node (.tri 4 1 5 742404 674010 672403 742404) (.node (.tri 7 1 3 744646 699939 696851 683622) (.tri 4 1 3 759603 700337 717837 717962))) (.node (.tri 7 2 7 751161 693754 751161 683336) (.tri 7 1 3 764537 688852 684274 698722)))) (.node (.node (.tri 7 1 5 741695 724512 680302 711445) (.tri 7 1 3 779882 744735 662825 677167)) (.tri 7 1 3 780080 719722 686216 674103))) (.node (.node (.tri 4 1 5 741695 693513 680302 741695) (.tri 4 1 3 779882 677167 663660 745479)) (.tri 4 1 3 780080 674103 687106 720570))) (.node (.node (.tri 1 1 3 732594 732594 722333 732594) (.tri 7 1 3 749043 732049 736131 746738)) (.tri 3 1 3 747403 728368 747403 728368))) (.node (.node (.tri 4 3 7 742875 691177 742875 742875) (.tri 7 1 3 780679 658052 707856 683173)) (.tri 4 1 3 780784 649695 732051 649695)))

theorem verify_R3_LRRLLRR : verifyCert 33057851239669421 2829 box_R3_LRRLLRR cert_R3_LRRLLRR = true := by decide

end HeightTransforms.Section3
