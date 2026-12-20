import Connes.GapFormal.Variance

/-! Dinur/paper/power.tex, lem:expose and thm:rate. Add a linear inequality over branches
instead of explicitly normalizing the two orthogonal sums. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset
set_option maxHeartbeats 1000000

variable {X Y A B U V : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {G : Game X Y A B} {ρ δ a : ℝ}

/-- Average the weighted angle bound before summing over branches (lem:expose). -/
lemma angle_avg (ht : G.total ≠ 0) (hq : G.qValue ≤ 1 - δ)
    (hd : 0 ≤ δ) (ha : 0 < a) (hb : a ≤ 1)
    (P : X → Projectors A U) (Q : Y → Projectors B V)
    (z : X → Y → U × V → ℂ) (v : U × V → ℂ) :
    a*(1-a)*δ * avg G (fun x y => BridgeJoin.sq (z x y)) ≤
    (1-a) * avg G (fun x y => event (z x y) (P x) (Q y) (reject G x y)) +
    a * avg G (fun x y => BridgeJoin.sq (z x y - v)) := by
  have hu : δ ≤ 1 := by linarith only [G.qValue_nonneg, hq]
  have hc : 0 < 1 - (1-a)*δ := by
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu)]
  have hl := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hb))
    (sub_nonneg.mpr (common_loss G ht hq P Q v))
  have h := avg_mono G fun x y =>
    angle_cell (z x y) v (P x) (Q y) (reject G x y) hd hu ha.le
  rw [avg_scale, avg_sub, avg_const G ht, avg_scale G (1-(1-a)*δ),
    avg_sub, avg_add, avg_scale, avg_scale, avg_scale] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hl.trans h) hc)

/-- The weighted form of the one-coordinate inequality. On summing over flags the last two costs
telescope. Choosing a after summation recovers the unsquared estimate (lem:expose). -/
theorem transfer (ht : G.total ≠ 0) (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ)
    (mc : Correlation G ρ) (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (P : X → Projectors A U) (Q : Y → Projectors B V)
    (z : X → Y → U × V → ℂ) (u : X → U × V → ℂ) (v : Y → U × V → ℂ) :
    (1-ρ)*(a*(1-a)*δ * avg G (fun x y => BridgeJoin.sq (z x y)) -
      (1-a) * avg G (fun x y => event (z x y) (P x) (Q y) (reject G x y))) ≤
    a * (avg G (fun x y => BridgeJoin.sq (z x y - v y)) +
      avg G (fun x y => BridgeJoin.sq (z x y - u x))) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (angle_avg ht hq hd ha hb P Q z (meanVec G z)) (sub_nonneg.mpr hu.le)
  have h₂ := mul_le_mul_of_nonneg_left (variance ht mc hr z u v) ha.le
  linarith only [h₁, h₂]

#print axioms transfer
end MIPStar.GapFormal
