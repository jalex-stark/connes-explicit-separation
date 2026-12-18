module

public import Connes.ShearSharp.Transport
public import Connes.ShearSharp.Movement
public import Mathlib.Algebra.Order.Group.MinMax

@[expose] public section
/-! Clip the displacement before squaring. This preserves the coefficient
on every certificate entry and gives a global Lipschitz estimate
proportional to the square root of the Markov energy. -/

namespace MIPStar.Connes.ShearSharp

open RootSOS Microstate ConnesRound ConnesALT ThomGame.Analysis Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem clip_bound {R a b : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(min a R)^2 / 2 - (min b R)^2 / 2| ≤ R * |a - b| := by
  have hd : |min a R - min b R| ≤ |a - b| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  have hs : 0 ≤ min a R + min b R := add_nonneg (le_min ha hR) (le_min hb hR)
  have hu : min a R + min b R ≤ 2 * R := by
    rw [two_mul]
    exact add_le_add (min_le_right ..) (min_le_right ..)
  rw [← sub_div, sq_sub_sq, abs_div, abs_mul, abs_of_nonneg hs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [mul_le_mul hu hd (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * R)]

variable {d : ℕ}

/-- A globally Lipschitz continuation of the short-word coefficient. -/
def clip (X : CMatrix d) (R : ℝ) (a : UnitaryMatrix d) : ℝ :=
  q X - (min (step X a) R)^2 / 2

theorem clip_lip (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) {R : ℝ} (hR : 0 ≤ R)
    (a b : UnitaryMatrix d) :
    |clip X R a - clip X R b| ≤ (2 * R) * (uCost d).dist a b := by
  rw [clip, clip, sub_sub_sub_cancel_left, abs_sub_comm]
  refine (clip_bound hR (step_nonneg _ _) (step_nonneg _ _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (step_lip X hX a b) hR).trans_eq (by ring)

theorem clip_short (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d)
    (w : Word) (hw : w.length ≤ 4) :
    clip X (20 * Real.sqrt (matrixCoordinateEnergy U X)) (ev U w) =
      pair (ad X 1) (ad X (ev U w)) := by
  have ht : step X (ev U w) ≤ 20 * Real.sqrt (matrixCoordinateEnergy U X) := by
    refine (step_word U X w).trans ?_
    have hl : (w.length : ℝ) ≤ 4 := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right hl (by positivity :
      0 ≤ 5 * Real.sqrt (matrixCoordinateEnergy U X))).trans_eq (by ring)
  rw [clip, min_eq_left ht, step_coefficient]

/-- The original SOS coefficient survives, with error proportional to both
the relation tolerance and the square root of the test energy. -/
theorem orbit_sharp (U : Fin 6 → UnitaryMatrix d) {δ : ℝ}
    (he : 0 ≤ δ) (h : UnsignedLaws U δ) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    269/1000 * (∑ j, q (bracket (U j).val X)) ≤
      q ((24 : ℝ) • (X - markov U X)) +
        (27857137/31250) * (2 * (20 * Real.sqrt (matrixCoordinateEnergy U X)) * δ) := by
  rw [UnsignedLaws, ← near_iff he] at h
  let R := 20 * Real.sqrt (matrixCoordinateEnergy U X)
  have hR : 0 ≤ R := by unfold R; positivity
  have ht := orbit_extension U (uCost d) h pair_pos (ad X) (ad_kernel X)
    (clip X R) (show 0 ≤ 2 * R by positivity) (clip_lip X hX hR) (clip_short U X)
  rw [movement_ad, lap_ad, pair_q] at ht
  exact ht

#print axioms clip_bound
#print axioms clip_lip
#print axioms orbit_sharp

end
end MIPStar.Connes.ShearSharp
