module

public import Connes.RootSOS.Abstract
public import Connes.RootSOS.UnsignedFee

@[expose] public section
/-! KAZHDAN.md §2 with only the unsigned law tests. -/

namespace MIPStar.Connes.RootSOS

open Witness
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] {B : Form V}

/-- The same rational inequality holds with only the three unsigned laws per
triple. The numerical error uses the precise cost for each sign combination. -/
theorem unsigned_orbit_gap (u : Fin 6 → G) (D : Cost G) {ε K : ℝ}
    (hu : AllTriples (Laws (D.Near ε)) u)
    (hb : Positive B) (v : G → V)
    (hv : ∀ a b, B (v a) (v b) = B (v 1) (v (a⁻¹ * b)))
    (hk : 0 ≤ K)
    (hf : ∀ a b, |B (v 1) (v a) - B (v 1) (v b)| ≤ K * D.dist a b) :
    269/1000 * movement B u v ≤
      B (lap u v) (lap u v) + (27857137/31250) * (K * ε) := by
  have h : cert.Rows := rowsChecked
  have hp := orbit_bound u hb v hv
  have ht := h.transport_weighted D u (unsigned_charged u D hu)
    (fun a => B (v 1) (v a)) hk hf
  rw [unsignedChecked] at ht
  linarith only [hp,ht]

#print axioms unsigned_orbit_gap
end MIPStar.Connes.RootSOS
