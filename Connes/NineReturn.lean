module

public import Connes.NineAlice
public import Connes.SquarePair

@[expose] public section
/-! NINE §2. Sandwiching twice a Bob outcome between the separating
selectors acts as identity on the origin, up to 38 mirror costs. -/
namespace MIPStar.Connes.Nine
open Square Matrix ThomGame.Analysis
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}

theorem times {X Y : Rect d k} (h : Close ε X Y) (c : ℂ) :
    Close (‖c‖*ε) (c • X) (c • Y) := by
  rw [Close,← smul_sub,size,rectHSNorm_smul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

variable (g : Magic T ε)
abbrev cut (j : J) := g.W 0 (move j)
abbrev cell (j : J) (b : I) := (g.q j).P b

theorem middle (j : J) : g.B (move j) = (g.q j).row 1 := by
  rw [g.B_move]
  exact Obs.col_middle _ _

end
end MIPStar.Connes.Nine
