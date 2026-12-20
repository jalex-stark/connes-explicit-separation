import Connes.Dinur.BridgeHybrid.Consistent
import Connes.Dinur.BridgePath.Interface
import Connes.Dinur.BridgeJoin.Unit

/-!
Convenience forms for the character board and for the extracted strategy.
The raw estimate applies at zero mass. Normalization is stated separately.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeHybrid
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open MIPStar.Connes.Dinur.BridgePath

variable {A B S T L ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
  {c11 c22 c41 c24 c44 : A → B → Bool}

/-- On a character board, the costs at 11 and 22 are already supplied. -/
theorem board_cap {R : Board L A B ι κ} {test : Tests L A B}
    {v : ι × κ → ℂ} {w : L → ι × κ → ℂ} {a e₂ e₃ m₂ m₃ : ℝ}
    (hc : Costs R v w test a e₂ e₃ m₂ m₃)
    (P4 : Projectors A ι) (Q4 : Projectors B κ)
    (D : Hybrid A B S T) (h : D.Checks test.c11 test.c22 c41 c24 c44)
    (h44 : Real.sqrt (event v P4 Q4 c44) ≤ e₂)
    (h41 : Real.sqrt (event v P4 R.col1 c41) ≤ e₂)
    (h24 : Real.sqrt (event v R.row2 Q4 c24) ≤ e₂) :
    Real.sqrt (event v R.row1 R.col2 D.loss12) ≤ (1 + 4 * Real.sqrt 2) * e₂ :=
  consistent_cap v R.row1 R.row2 P4 R.col1 R.col2 Q4 D h h44 h41 hc.c11 h24 hc.c22

theorem root_rescale (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (test : A → B → Bool) (p : ℝ) :
    Real.sqrt (event ((Real.sqrt p)⁻¹ • v) P Q test) =
      Real.sqrt (event v P Q test) / Real.sqrt p := by
  rw [event_scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    div_eq_inv_mul]

/-- Normalize the state and retain the raw event masses on the right. -/
theorem consistent_normalized (v : ι × κ → ℂ)
    (P1 P2 P4 : Projectors A ι) (Q1 Q2 Q4 : Projectors B κ)
    (D : Hybrid A B S T) (h : D.Checks c11 c22 c41 c24 c44) :
    Real.sqrt (event ((Real.sqrt (BridgeJoin.sq v))⁻¹ • v) P1 Q2 D.loss12) ≤
      (Real.sqrt (event v P4 Q4 c44) + Real.sqrt 2 *
        (Real.sqrt (event v P4 Q1 c41) + Real.sqrt (event v P1 Q1 c11) +
         Real.sqrt (event v P2 Q4 c24) + Real.sqrt (event v P2 Q2 c22))) /
        Real.sqrt (BridgeJoin.sq v) := by
  rw [root_rescale]
  exact div_le_div_of_nonneg_right (consistent v P1 P2 P4 Q1 Q2 Q4 D h) (Real.sqrt_nonneg _)

section Extracted
variable {X Y : Type} {p : ℝ} {α : X → ℝ} {β : Y → ℝ} {m : X → Y → A → B → ℝ}
  (R : Transfer ι κ p α β m) (x1 x2 x4 : X) (y1 y2 y4 : Y)
  (D : Hybrid A B S T) {bad : X → Y → A → B → Bool} {d : X → Y → ℝ}

/-- Raw-vector conclusion for the failure estimates in a Guarantee.
The role inputs need only be supplied at the six prompts used here. -/
theorem transfer_consistent (hp : p ≤ 1)
    (hf : ∀ x y, mass (m x y) (bad x y) ≤ d x y * (1-p))
    (h : D.Checks (bad x1 y1) (bad x2 y2) (bad x4 y1) (bad x2 y4) (bad x4 y4)) :
    Real.sqrt (event R.ξ (R.P x1) (R.Q y2) D.loss12) ≤
      (cost (α x4) (β y4) (d x4 y4) + Real.sqrt 2 *
        (cost (α x4) (β y1) (d x4 y1) + cost (α x1) (β y1) (d x1 y1) +
         cost (α x2) (β y4) (d x2 y4) + cost (α x2) (β y2) (d x2 y2))) *
         Real.sqrt (1-p) := by
  have bound (x : X) (y : Y) := R.fail_ref hp x y (bad x y) (hf x y)
  have sum := add_le_add (add_le_add (add_le_add (bound x4 y1) (bound x1 y1))
    (bound x2 y4)) (bound x2 y2)
  have head := consistent R.ξ (R.P x1) (R.P x2) (R.P x4) (R.Q y1) (R.Q y2) (R.Q y4) D h
  refine head.trans ((add_le_add (bound x4 y4)
      (mul_le_mul_of_nonneg_left sum (Real.sqrt_nonneg _))).trans_eq ?_)
  ring

/-- The resulting strategy is normalized for positive mass. The square-root
factor on the left keeps the original common scale in the final comparison. -/
theorem transfer_unit_cap (hp : 0 < p) (hp' : p ≤ 1)
    (hf : ∀ x y, mass (m x y) (bad x y) ≤ d x y * (1-p))
    (h : D.Checks (bad x1 y1) (bad x2 y2) (bad x4 y1) (bad x2 y4) (bad x4 y4))
    {e : ℝ}
    (e44 : cost (α x4) (β y4) (d x4 y4) ≤ e)
    (e41 : cost (α x4) (β y1) (d x4 y1) ≤ e)
    (e11 : cost (α x1) (β y1) (d x1 y1) ≤ e)
    (e24 : cost (α x2) (β y4) (d x2 y4) ≤ e)
    (e22 : cost (α x2) (β y2) (d x2 y2) ≤ e) :
    Real.sqrt p * Real.sqrt (event R.unit (R.P x1) (R.Q y2) D.loss12) ≤
      (1 + 4 * Real.sqrt 2) * e * Real.sqrt (1-p) := by
  have h0 := transfer_consistent R x1 x2 x4 y1 y2 y4 D hp' hf h
  rw [R.unit_eval hp, Real.sqrt_mul hp.le] at h0
  refine h0.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have he := add_le_add (add_le_add (add_le_add e41 e11) e24) e22
  refine (add_le_add e44 (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))).trans_eq ?_
  ring

end Extracted

#print axioms board_cap
#print axioms consistent_normalized
#print axioms transfer_consistent
#print axioms transfer_unit_cap

end MIPStar.Connes.Dinur.BridgeHybrid
