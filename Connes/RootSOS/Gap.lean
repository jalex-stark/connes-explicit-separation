module

public import Connes.RootSOS.Conjugate
public import Connes.RootSOS.Unsigned

@[expose] public section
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

/-- Sharp signed-law transport estimate, homogeneous in the test matrix. -/
theorem conjugation_gap_norm (u : Fin 6 → unitary (M d)) {ε : ℝ}
    (he : 0 ≤ ε) (h : SignedLaws u ε) (x : M d) :
    269/1000 * (∑ j, q (bracket (u j).val x)) ≤
      q ((24 : ℝ) • (x - markov u x)) + (15148419/12500) * ‖x‖^2 * ε := by
  rw [SignedLaws, ← near_iff he] at h
  have t := orbit_gap u (uCost d) h pair_pos (ad x) (ad_kernel x)
    (show 0 ≤ 2 * ‖x‖^2 by positivity) (ad_coefficient_norm x)
  rw [movement_ad, lap_ad, pair_q] at t
  exact t.trans_eq (by ring)

/-- Sharp unsigned-law transport estimate, homogeneous in the test matrix.
A mixed-sign law is charged twice and two inverse signs are charged three times. -/
theorem unsigned_conjugation_gap_norm (u : Fin 6 → unitary (M d)) {ε : ℝ}
    (he : 0 ≤ ε) (h : UnsignedLaws u ε) (x : M d) :
    269/1000 * (∑ j, q (bracket (u j).val x)) ≤
      q ((24 : ℝ) • (x - markov u x)) + (27857137/15625) * ‖x‖^2 * ε := by
  rw [UnsignedLaws, ← near_iff he] at h
  have t := unsigned_orbit_gap u (uCost d) h pair_pos (ad x) (ad_kernel x)
    (show 0 ≤ 2 * ‖x‖^2 by positivity) (ad_coefficient_norm x)
  rw [movement_ad, lap_ad, pair_q] at t
  exact t.trans_eq (by ring)

/-- KAZHDAN.md §2, signed version with the paper's power-of-two error constant. -/
theorem conjugation_gap (u : Fin 6 → unitary (M d)) {ε : ℝ}
    (he : 0 ≤ ε) (h : SignedLaws u ε) (x : M d) (hx : ‖x‖ ≤ 1) :
    269/1000 * (∑ j, q (bracket (u j).val x)) ≤
      q ((24 : ℝ) • (x - markov u x)) + 2048 * ε := by
  refine (conjugation_gap_norm u he h x).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right
    (by linarith only [pow_le_one₀ (norm_nonneg x) hx (n := 2)]) he

/-- KAZHDAN.md §2, strengthened to require only the eighteen unsigned laws. -/
theorem unsigned_conjugation_gap (u : Fin 6 → unitary (M d)) {ε : ℝ}
    (he : 0 ≤ ε) (h : UnsignedLaws u ε) (x : M d) (hx : ‖x‖ ≤ 1) :
    269/1000 * (∑ j, q (bracket (u j).val x)) ≤
      q ((24 : ℝ) • (x - markov u x)) + 2048 * ε := by
  refine (unsigned_conjugation_gap_norm u he h x).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right
    (by linarith only [pow_le_one₀ (norm_nonneg x) hx (n := 2)]) he

/-- Direct form for ALT's lazy Markov operator and energy. -/
theorem unsigned_markov_gap (u : Fin 6 → unitary (M d)) {ε : ℝ}
    (he : 0 ≤ ε) (h : UnsignedLaws u ε) (x : M d) :
    269/24000 * energy (fun j => (u j).val) x ≤
      q (x - markov u x) + (27857137/9000000) * ‖x‖^2 * ε := by
  have t := unsigned_conjugation_gap_norm u he h x
  have e (y : M d) : q ((24 : ℝ) • y) = 576 * q y := by
    simp only [q, conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, tr_smul]
    ring
  rw [e] at t
  simp only [energy, Nat.cast_ofNat]
  linarith only [t]

#print axioms exact_conjugation_gap
#print axioms conjugation_gap_norm
#print axioms unsigned_conjugation_gap_norm
#print axioms conjugation_gap
#print axioms unsigned_conjugation_gap
#print axioms unsigned_markov_gap

end
end MIPStar.Connes.RootSOS
