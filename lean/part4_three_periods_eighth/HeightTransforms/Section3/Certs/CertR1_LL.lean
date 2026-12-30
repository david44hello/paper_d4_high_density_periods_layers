-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

@[expose] public section
namespace HeightTransforms.Section3

def box_R1_LL : Box := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 182500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }

def cert_R1_LL : Cert := (.node .discard (.node (.tri 1 1 3 796868 796868 796868 796868) (.node (.tri 1 1 3 737394 737394 601040 672681) (.node (.tri 2 1 3 737394 672681 601040 737394) (.node (.tri 2 1 3 737394 672681 601040 737394) (.node (.tri 4 1 5 737394 672681 601040 737394) (.node (.tri 1 1 3 767707 767707 672681 767707) (.node (.tri 1 1 3 737394 737394 672681 737394) (.node (.node (.tri 1 1 3 705779 705779 601040 705779) (.node (.tri 7 1 3 737394 705779 601040 705779) (.node (.tri 7 1 5 737394 705779 601040 705779) (.node (.tri 1 1 3 737394 737394 619728 721761) (.tri 7 1 3 736981 727214 610972 692421))))) (.node (.node (.tri 2 1 3 737394 672681 601040 737394) (.node (.tri 4 1 5 737394 672681 601040 737394) (.node (.tri 2 1 3 737394 721761 619728 737394) (.tri 4 1 3 736981 692593 611364 727378)))) (.node (.node (.tri 7 1 7 737394 672681 737394 601040) (.node (.tri 2 1 3 737394 721761 619728 737394) (.tri 7 1 3 736981 691327 609733 727214))) (.node (.tri 4 1 5 720246 672681 579874 720246) (.tri 4 1 3 729399 713691 588666 713691)))))))))))))

theorem verify_R1_LL : verifyCert 41683333052665557 2600 box_R1_LL cert_R1_LL = true := by decide

end HeightTransforms.Section3
