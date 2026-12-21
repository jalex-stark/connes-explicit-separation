import Connes.ShearSharp.Transport

/-! The actual two endpoints of every certificate rewrite suffice for
the pointwise transport. Even for a zero coefficient we use the output
of the stored walk. No condition on the label of a zero cell is needed. -/

namespace MIPStar.Connes.Weighted

open RootSOS RootSOS.Witness Finset

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] {B : Form V}

def endpoints (u : Fin 6 → G) (p : Site) : G × G :=
  let w := cert.product p.1 p.2
  (ev u w, ev u (walk w (cert.path p.1 p.2) (cert.count p.1 p.2)))

end MIPStar.Connes.Weighted
