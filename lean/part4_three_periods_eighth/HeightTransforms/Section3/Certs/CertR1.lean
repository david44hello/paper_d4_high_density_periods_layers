-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.Certs.CertR1_LL
public import HeightTransforms.Section3.Certs.CertR1_LRL
public import HeightTransforms.Section3.Certs.CertR1_LRRL
public import HeightTransforms.Section3.Certs.CertR1_LRRR
public import HeightTransforms.Section3.Certs.CertR1_RLLL
public import HeightTransforms.Section3.Certs.CertR1_RLLR
public import HeightTransforms.Section3.Certs.CertR1_RLR
public import HeightTransforms.Section3.Certs.CertR1_RR

@[expose] public section
namespace HeightTransforms.Section3

def cert_R1 : Cert := (.node (.node cert_R1_LL (.node cert_R1_LRL (.node cert_R1_LRRL cert_R1_LRRR))) (.node (.node (.node cert_R1_RLLL cert_R1_RLLR) cert_R1_RLR) cert_R1_RR))

theorem verify_R1 : verifyCert 41683333052665557 2600 rootBox cert_R1 = true := by
  unfold cert_R1
  refine verifyCert_node (b1 := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (bl := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (br := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (by decide) (by decide) ?_ ?_
  ·
    refine verifyCert_node (b1 := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 182500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
    ·
      exact verify_R1_LL
    ·
      refine verifyCert_node (b1 := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 182500, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
      ·
        exact verify_R1_LRL
      ·
        refine verifyCert_node (b1 := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 182500, l1 := 182500, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 182500, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 182500, l1 := 182500, l2 := 182500, l3 := 0, l4 := 0, l5 := 0, h0 := 365000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
        ·
          exact verify_R1_LRRL
        ·
          exact verify_R1_LRRR
  ·
    refine verifyCert_node (b1 := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (bl := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (br := { l0 := 365000, l1 := 365000, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }) (by decide) (by decide) ?_ ?_
    ·
      refine verifyCert_node (b1 := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 730000 }) (bl := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 365000, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 730000 }) (by decide) (by decide) ?_ ?_
      ·
        refine verifyCert_node (b1 := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (bl := { l0 := 365000, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 547500, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (br := { l0 := 547500, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, h0 := 730000, h1 := 365000, h2 := 365000, h3 := 365000, h4 := 365000, h5 := 365000 }) (by decide) (by decide) ?_ ?_
        ·
          exact verify_R1_RLLL
        ·
          exact verify_R1_RLLR
      ·
        exact verify_R1_RLR
    ·
      exact verify_R1_RR

end HeightTransforms.Section3
