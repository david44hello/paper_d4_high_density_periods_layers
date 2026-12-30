-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.Certs.CertR3_LL
public import HeightTransforms.Section3.Certs.CertR3_LRLL
public import HeightTransforms.Section3.Certs.CertR3_LRLR
public import HeightTransforms.Section3.Certs.CertR3_LRRLLLLL
public import HeightTransforms.Section3.Certs.CertR3_LRRLLLLR
public import HeightTransforms.Section3.Certs.CertR3_LRRLLLRL
public import HeightTransforms.Section3.Certs.CertR3_LRRLLLRRL
public import HeightTransforms.Section3.Certs.CertR3_LRRLLLRRR
public import HeightTransforms.Section3.Certs.CertR3_LRRLLRLL
public import HeightTransforms.Section3.Certs.CertR3_LRRLLRLRL
public import HeightTransforms.Section3.Certs.CertR3_LRRLLRLRR
public import HeightTransforms.Section3.Certs.CertR3_LRRLLRR
public import HeightTransforms.Section3.Certs.CertR3_LRRLR
public import HeightTransforms.Section3.Certs.CertR3_LRRRLLLL
public import HeightTransforms.Section3.Certs.CertR3_LRRRLLLRL
public import HeightTransforms.Section3.Certs.CertR3_LRRRLLLRRL
public import HeightTransforms.Section3.Certs.CertR3_LRRRLLLRRRL
public import HeightTransforms.Section3.Certs.CertR3_LRRRLLLRRRR
public import HeightTransforms.Section3.Certs.CertR3_LRRRLLR
public import HeightTransforms.Section3.Certs.CertR3_LRRRLR
public import HeightTransforms.Section3.Certs.CertR3_LRRRR
public import HeightTransforms.Section3.Certs.CertR3_RLLLL
public import HeightTransforms.Section3.Certs.CertR3_RLLLRL
public import HeightTransforms.Section3.Certs.CertR3_RLLLRR
public import HeightTransforms.Section3.Certs.CertR3_RLLR
public import HeightTransforms.Section3.Certs.CertR3_RLR
public import HeightTransforms.Section3.Certs.CertR3_RR

@[expose] public section
namespace HeightTransforms.Section3

def cert_R3 : Cert := (.node (.node cert_R3_LL (.node (.node cert_R3_LRLL cert_R3_LRLR) (.node (.node (.node (.node (.node cert_R3_LRRLLLLL cert_R3_LRRLLLLR) (.node cert_R3_LRRLLLRL (.node cert_R3_LRRLLLRRL cert_R3_LRRLLLRRR))) (.node (.node cert_R3_LRRLLRLL (.node cert_R3_LRRLLRLRL cert_R3_LRRLLRLRR)) cert_R3_LRRLLRR)) cert_R3_LRRLR) (.node (.node (.node (.node cert_R3_LRRRLLLL (.node cert_R3_LRRRLLLRL (.node cert_R3_LRRRLLLRRL (.node cert_R3_LRRRLLLRRRL cert_R3_LRRRLLLRRRR)))) cert_R3_LRRRLLR) cert_R3_LRRRLR) cert_R3_LRRRR)))) (.node (.node (.node (.node cert_R3_RLLLL (.node cert_R3_RLLLRL cert_R3_RLLLRR)) cert_R3_RLLR) cert_R3_RLR) cert_R3_RR))

theorem verify_R3 : verifyCert 33057851239669421 2829 rootBox cert_R3 = true := by
  unfold cert_R3
  refine verifyCert_node (b1 := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (bl := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (br := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (by decide) (by decide) ?_ ?_
  ·
    refine verifyCert_node (b1 := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 182500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
    ·
      exact verify_R3_LL
    ·
      refine verifyCert_node (b1 := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 182500, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
      ·
        refine verifyCert_node (b1 := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 182500, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 365000 }) (bl := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 182500, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 182500 }) (br := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 182500, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 365000 }) (by decide) (by decide) ?_ ?_
        ·
          exact verify_R3_LRLL
        ·
          exact verify_R3_LRLR
      ·
        refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
        ·
          refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 182500, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
          ·
            refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
            ·
              refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 182500 }) (br := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 365000 }) (by decide) (by decide) ?_ ?_
              ·
                refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 182500 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 273750, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 182500 }) (br := { l0 := 273750, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 182500 }) (by decide) (by decide) ?_ ?_
                ·
                  exact verify_R3_LRRLLLLL
                ·
                  exact verify_R3_LRRLLLLR
              ·
                refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 182500, h0 := 273750, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 365000 }) (br := { l0 := 273750, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 365000 }) (by decide) (by decide) ?_ ?_
                ·
                  exact verify_R3_LRRLLLRL
                ·
                  refine verifyCert_node (b1 := { l0 := 273750, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 179698, h5 := 365000 }) (bl := { l0 := 273750, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 273750, h2 := 182500, h3 := 182500, h4 := 179698, h5 := 365000 }) (br := { l0 := 273750, l1 := 273750, l2 := 0, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 179698, h5 := 365000 }) (by decide) (by decide) ?_ ?_
                  ·
                    exact verify_R3_LRRLLLRRL
                  ·
                    exact verify_R3_LRRLLLRRR
            ·
              refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 270014 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 135007 }) (br := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 182500, l5 := 135007, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 270014 }) (by decide) (by decide) ?_ ?_
              ·
                refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 135007 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 182500, l5 := 0, h0 := 273750, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 135007 }) (br := { l0 := 273750, l1 := 182500, l2 := 0, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 135007 }) (by decide) (by decide) ?_ ?_
                ·
                  exact verify_R3_LRRLLRLL
                ·
                  refine verifyCert_node (b1 := { l0 := 273750, l1 := 182500, l2 := 0, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 135007 }) (bl := { l0 := 273750, l1 := 182500, l2 := 0, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 273750, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 135007 }) (br := { l0 := 273750, l1 := 273750, l2 := 0, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 135007 }) (by decide) (by decide) ?_ ?_
                  ·
                    exact verify_R3_LRRLLRLRL
                  ·
                    exact verify_R3_LRRLLRLRR
              ·
                exact verify_R3_LRRLLRR
          ·
            exact verify_R3_LRRLR
        ·
          refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 182500, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
          ·
            refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
            ·
              refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (br := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 365000 }) (by decide) (by decide) ?_ ?_
              ·
                refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (bl := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 273750, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (br := { l0 := 273750, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (by decide) (by decide) ?_ ?_
                ·
                  exact verify_R3_LRRRLLLL
                ·
                  refine verifyCert_node (b1 := { l0 := 273750, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (bl := { l0 := 273750, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 273750, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (br := { l0 := 273750, l1 := 273750, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (by decide) (by decide) ?_ ?_
                  ·
                    exact verify_R3_LRRRLLLRL
                  ·
                    refine verifyCert_node (b1 := { l0 := 273750, l1 := 273750, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 155178, h5 := 155178 }) (bl := { l0 := 273750, l1 := 273750, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 273750, h3 := 182500, h4 := 155178, h5 := 155178 }) (br := { l0 := 273750, l1 := 273750, l2 := 273750, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 155178, h5 := 155178 }) (by decide) (by decide) ?_ ?_
                    ·
                      exact verify_R3_LRRRLLLRRL
                    ·
                      refine verifyCert_node (b1 := { l0 := 273750, l1 := 273750, l2 := 273750, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 83690, h4 := 83690, h5 := 83690 }) (bl := { l0 := 273750, l1 := 273750, l2 := 273750, l3 := 0, l4 := 0, l5 := 0, h0 := 319375, h1 := 365000, h2 := 365000, h3 := 83690, h4 := 83690, h5 := 83690 }) (br := { l0 := 319375, l1 := 273750, l2 := 273750, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 83690, h4 := 83690, h5 := 83690 }) (by decide) (by decide) ?_ ?_
                      ·
                        exact verify_R3_LRRRLLLRRRL
                      ·
                        exact verify_R3_LRRRLLLRRRR
              ·
                exact verify_R3_LRRRLLR
            ·
              exact verify_R3_LRRRLR
          ·
            exact verify_R3_LRRRR
  ·
    refine verifyCert_node (b1 := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (bl := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (br := { l0 := 365000, l1 := 365000, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (by decide) (by decide) ?_ ?_
    ·
      refine verifyCert_node (b1 := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 730000 }) (bl := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 365000, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 730000 }) (by decide) (by decide) ?_ ?_
      ·
        refine verifyCert_node (b1 := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 547500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
        ·
          refine verifyCert_node (b1 := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 182500, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 365000, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
          ·
            exact verify_R3_RLLLL
          ·
            refine verifyCert_node (b1 := { l0 := 365000, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 365000, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 182500, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 365000, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
            ·
              exact verify_R3_RLLLRL
            ·
              exact verify_R3_RLLLRR
        ·
          exact verify_R3_RLLR
      ·
        exact verify_R3_RLR
    ·
      exact verify_R3_RR

end HeightTransforms.Section3
