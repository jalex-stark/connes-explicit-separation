import Connes.Dinur.BridgeHybrid.Bound
import Deprecated.Connes.Dinur.BridgeHybrid.Consistent

/-! Declarations formerly in `Connes.Dinur.BridgeHybrid.Bound` that no main theorem uses. -/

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

end Extracted

#print axioms board_cap
#print axioms consistent_normalized

end MIPStar.Connes.Dinur.BridgeHybrid
