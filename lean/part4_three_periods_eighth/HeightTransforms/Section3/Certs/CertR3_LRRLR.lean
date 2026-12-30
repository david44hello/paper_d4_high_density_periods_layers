-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R3_LRRLR : Box := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 182500, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 365000, h4 := 365000, h5 := 365000 }

def cert_R3_LRRLR : Cert := (.node (.node (.node (.node (.node (.node (.node (.tri 7 1 3 826922 698426 626877 670018) (.node (.tri 7 1 3 826922 672681 626877 695862) (.tri 7 1 3 821144 672681 598059 670018))) (.node (.node .discard (.tri 7 1 3 855822 660349 656423 676901)) (.node .discard .discard))) (.node (.node (.node (.tri 7 1 5 826922 698426 626877 670018) (.node (.tri 7 1 5 826922 672681 598059 670018) (.tri 7 1 5 822128 672681 620539 690158))) (.node (.node .discard (.tri 7 1 5 849852 648290 603591 700825)) (.node .discard .discard))) (.node (.node (.node (.tri 7 1 3 823999 694962 594010 643137) (.tri 7 1 3 820477 715877 618350 643137)) (.tri 7 1 5 816856 715877 613537 638511)) (.tri 7 1 3 843900 686738 612112 596298)))) (.node (.node (.node (.node (.tri 7 1 7 825630 631414 825630 608672) (.node (.tri 7 1 7 825630 601040 825630 638683) (.tri 7 1 7 817697 601040 817697 628393))) (.node (.node .discard (.tri 7 2 6 824164 657368 599893 686649)) (.node (.node .discard .discard) .discard))) (.node (.node (.node (.node (.tri 7 1 3 835961 645399 615889 720794) (.tri 7 1 3 836135 658119 607069 699385)) (.tri 7 1 3 814075 638626 609830 712600)) (.tri 7 2 6 811602 716435 618878 643024)) (.node (.tri 7 1 3 835621 600886 614772 685113) .discard))) (.node (.node (.node (.node (.tri 7 1 5 832702 637867 601009 705752) (.tri 7 1 5 830535 648933 588383 684711)) (.tri 7 1 5 811578 637867 606492 710428)) (.tri 7 2 6 807272 643766 614767 712217)) (.node (.node .discard .discard) .discard)))) (.node (.node (.node (.node .discard .discard) (.node (.node (.node .discard .discard) .discard) .discard)) (.node (.node (.node .discard .discard) .discard) (.node .discard .discard))) (.node (.node .discard .discard) (.tri 7 2 6 898222 677308 576997 677308)))) (.node (.node (.node (.node (.node (.tri 7 1 3 820012 701564 660119 698079) (.node (.tri 7 1 3 820012 668257 660119 664597) .discard)) (.node (.tri 7 1 3 798727 716111 640079 670101) .discard)) (.node (.tri 7 1 3 795773 663804 629756 706899) .discard)) (.node (.tri 7 1 3 803436 676575 680448 676575) .discard)) (.node (.tri 7 1 3 841344 635222 697060 635222) .discard))) (.node (.node (.node (.node (.node (.tri 7 1 5 820012 701564 660119 698079) (.node (.tri 7 1 5 820012 668257 624606 698079) .discard)) (.node (.tri 7 1 5 798727 716111 640079 670101) .discard)) (.node (.tri 7 1 5 795773 663804 629756 706899) (.tri 7 1 3 866349 722395 620111 631945))) .discard) (.node (.node .discard .discard) .discard)))

theorem verify_R3_LRRLR : verifyCert 33057851239669421 2829 box_R3_LRRLR cert_R3_LRRLR = true := by decide

end HeightTransforms.Section3
