-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R2_RLR : Box := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 365000, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 730000 }

def cert_R2_RLR : Cert := (.node (.node (.node (.node .discard (.node (.node (.node (.tri 3 1 3 807066 579271 807066 635059) (.node (.tri 3 1 3 763945 617398 763945 617398) (.tri 3 1 3 794365 599381 794365 599381))) (.node (.node (.tri 3 1 3 783529 617398 783529 641473) (.tri 3 1 3 811828 663400 811828 630646)) (.node (.node .discard (.tri 3 1 3 834653 615728 834653 636416)) (.tri 3 1 3 808619 608837 808619 608837)))) (.node (.node (.tri 3 3 7 777904 777904 610243 641473) (.tri 3 1 3 809618 599029 809618 689489)) (.node (.tri 3 3 7 775205 775205 624377 624377) (.tri 3 3 7 808619 808619 608837 608837))))) (.node (.node .discard (.node (.node (.node (.tri 3 3 7 817359 817359 645664 581974) (.tri 3 3 7 814391 814391 615965 609361)) (.tri 3 3 7 797344 797344 604064 598635)) (.node (.node (.node .discard .discard) .discard) .discard))) (.node .discard (.node (.node .discard .discard) .discard)))) (.node (.node (.node (.node (.node (.node (.tri 3 1 3 807359 575240 807359 706878) (.tri 3 1 3 796577 590023 796577 682024)) (.node (.node (.tri 3 1 3 814321 565664 814321 656234) (.tri 3 3 7 808254 808254 707900 575240)) (.node .discard .discard))) (.node (.tri 3 1 3 789585 590724 789585 673231) .discard)) (.node (.tri 3 3 7 789585 789585 673231 590724) .discard)) (.node (.node (.node (.node (.tri 3 1 3 811419 589235 811419 731831) (.tri 3 1 3 824178 571911 824178 759318)) (.node (.tri 3 3 7 814614 814614 743780 578587) (.tri 3 1 3 836772 570695 836772 743805))) (.node (.tri 3 1 3 815996 560142 815996 759253) (.tri 3 1 3 851127 576665 851127 766766))) (.tri 3 3 7 831964 831964 732987 553223))) (.node (.node (.node (.node (.tri 3 3 7 803702 803702 692532 587440) .discard) (.tri 3 1 3 861382 534161 861382 672979)) (.tri 3 3 7 828103 828103 687942 547713)) .discard))) (.node (.node (.node (.node (.tri 3 3 7 793647 793647 598905 598905) (.node (.node (.node .discard (.tri 3 1 3 927414 596057 927414 616047)) (.node .discard .discard)) (.node (.node .discard .discard) (.node .discard .discard)))) (.node (.tri 3 3 7 793647 793647 598905 598905) (.node (.node (.node .discard .discard) (.node .discard .discard)) (.node (.node .discard .discard) (.node .discard .discard))))) (.node (.node (.node (.tri 3 3 7 816987 816987 654019 572038) .discard) .discard) .discard)) (.node (.node .discard .discard) (.node (.node .discard .discard) (.node .discard .discard)))))

theorem verify_R2_RLR : verifyCert 36982248520710059 2750 box_R2_RLR cert_R2_RLR = true := by decide

end HeightTransforms.Section3
