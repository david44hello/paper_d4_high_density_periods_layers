-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.Certs.CertR2_LL
public import HeightTransforms.Section3.Certs.CertR2_LRL
public import HeightTransforms.Section3.Certs.CertR2_LRRLLLL
public import HeightTransforms.Section3.Certs.CertR2_LRRLLLR
public import HeightTransforms.Section3.Certs.CertR2_LRRLLR
public import HeightTransforms.Section3.Certs.CertR2_LRRLR
public import HeightTransforms.Section3.Certs.CertR2_LRRRLLLL
public import HeightTransforms.Section3.Certs.CertR2_LRRRLLLRL
public import HeightTransforms.Section3.Certs.CertR2_LRRRLLLRR
public import HeightTransforms.Section3.Certs.CertR2_LRRRLLR
public import HeightTransforms.Section3.Certs.CertR2_LRRRLR
public import HeightTransforms.Section3.Certs.CertR2_LRRRR
public import HeightTransforms.Section3.Certs.CertR2_RLLLL
public import HeightTransforms.Section3.Certs.CertR2_RLLLRL
public import HeightTransforms.Section3.Certs.CertR2_RLLLRR
public import HeightTransforms.Section3.Certs.CertR2_RLLR
public import HeightTransforms.Section3.Certs.CertR2_RLR
public import HeightTransforms.Section3.Certs.CertR2_RR

@[expose] public section
namespace HeightTransforms.Section3

def cert_R2 : Cert := (.node (.node cert_R2_LL (.node cert_R2_LRL (.node (.node (.node (.node cert_R2_LRRLLLL cert_R2_LRRLLLR) cert_R2_LRRLLR) cert_R2_LRRLR) (.node (.node (.node (.node cert_R2_LRRRLLLL (.node cert_R2_LRRRLLLRL cert_R2_LRRRLLLRR)) cert_R2_LRRRLLR) cert_R2_LRRRLR) cert_R2_LRRRR)))) (.node (.node (.node (.node cert_R2_RLLLL (.node cert_R2_RLLLRL cert_R2_RLLLRR)) cert_R2_RLLR) cert_R2_RLR) cert_R2_RR))

theorem verify_R2 : verifyCert 36982248520710059 2750 rootBox cert_R2 = true := by
  unfold cert_R2
  refine verifyCert_node (b1 := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (bl := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (br := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (by decide) (by decide) ?_ ?_
  ·
    refine verifyCert_node (b1 := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 182500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
    ·
      exact verify_R2_LL
    ·
      refine verifyCert_node (b1 := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 182500, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
      ·
        exact verify_R2_LRL
      ·
        refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
        ·
          refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 182500, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
          ·
            refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
            ·
              refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 182500 }) (br := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 182500, h4 := 182500, h5 := 365000 }) (by decide) (by decide) ?_ ?_
              ·
                exact verify_R2_LRRLLLL
              ·
                exact verify_R2_LRRLLLR
            ·
              exact verify_R2_LRRLLR
          ·
            exact verify_R2_LRRLR
        ·
          refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 182500, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
          ·
            refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 182500, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
            ·
              refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (br := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 182500, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 365000 }) (by decide) (by decide) ?_ ?_
              ·
                refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (bl := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 273750, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (br := { l0 := 273750, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (by decide) (by decide) ?_ ?_
                ·
                  exact verify_R2_LRRRLLLL
                ·
                  refine verifyCert_node (b1 := { l0 := 273750, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (bl := { l0 := 273750, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 273750, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (br := { l0 := 273750, l1 := 273750, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 182500, h4 := 182500, h5 := 182500 }) (by decide) (by decide) ?_ ?_
                  ·
                    exact verify_R2_LRRRLLLRL
                  ·
                    exact verify_R2_LRRRLLLRR
              ·
                exact verify_R2_LRRRLLR
            ·
              exact verify_R2_LRRRLR
          ·
            exact verify_R2_LRRRR
  ·
    refine verifyCert_node (b1 := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (bl := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (br := { l0 := 365000, l1 := 365000, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (by decide) (by decide) ?_ ?_
    ·
      refine verifyCert_node (b1 := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 730000 }) (bl := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 365000, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 730000 }) (by decide) (by decide) ?_ ?_
      ·
        refine verifyCert_node (b1 := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 547500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
        ·
          refine verifyCert_node (b1 := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 182500, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 365000, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
          ·
            exact verify_R2_RLLLL
          ·
            refine verifyCert_node (b1 := { l0 := 365000, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 365000, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 182500, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 365000, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
            ·
              exact verify_R2_RLLLRL
            ·
              exact verify_R2_RLLLRR
        ·
          exact verify_R2_RLLR
      ·
        exact verify_R2_RLR
    ·
      exact verify_R2_RR

end HeightTransforms.Section3
