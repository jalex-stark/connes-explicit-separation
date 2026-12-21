import Connes.RootSOS.Conjugate
import Connes.RootSOS.Abstract
import Connes.RootSOS.UnsignedFee

/-! KAZHDAN.md §2. A kernel-verified 269/1000 spectral inequality for all six-shear
conjugation actions. The tolerance is uniform in the matrix dimension. The bound
for general test matrices is homogeneous in their operator norm. -/

namespace MIPStar.Connes.RootSOS

open Microstate ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

theorem lap_ad (u : Fin 6 → unitary (M d)) (x : M d) :
    lap u (ad x) = (24 : ℝ) • (x - markov u x) := ad_markov u x

theorem movement_ad (u : Fin 6 → unitary (M d)) (x : M d) :
    movement pair u (ad x) = ∑ j, q (bracket (u j).val x) := by
  simp only [movement, pair_q, ad_bracket]

/-- Exact six-shear estimate on every test matrix. There are no continuity
or linear independence assumptions on the six generators. -/
theorem exact_conjugation_gap (u : Fin 6 → unitary (M d))
    (h : AllTriples (Laws Eq) u) (x : M d) :
    269/1000 * (∑ j, q (bracket (u j).val x)) ≤ q ((24 : ℝ) • (x - markov u x)) := by
  have t := exact_gap u h pair_pos (ad x) (ad_kernel x)
  rwa [movement_ad, lap_ad, pair_q] at t

#print axioms exact_conjugation_gap

end
end MIPStar.Connes.RootSOS
