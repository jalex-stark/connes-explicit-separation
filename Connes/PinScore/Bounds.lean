import Connes.PinScore.Reverse
import Connes.PinScore.OldTest
import Connes.PinScore.Rows
import Connes.PinScore.Book
import Connes.PinScore.Operators
import LeanMipstar.Game.Projective

/-! Convert unnormalized losses into explicit upper bounds at both orientations. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)

variable {l w : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Y]
    (G : Game X Y Bit Bit) (M L c : ℝ)

theorem ceiling (hM : 0 < M) (hc : 0 < c) (h : G.total = c * M)
    (p : Corr X Y Bit Bit) (hp : p.IsProb) (hL : c*L ≤ cost G p) :
    G.winProb p ≤ 1-L/M := by
  classical
  rw [BinaryScore.cost_eq _ _ hp (h.symm ▸ (mul_pos hc hM).ne'),h, mul_assoc] at hL
  have h₀ := (le_of_mul_le_mul_left hL hc)
  rw [le_sub_comm,div_le_iff₀ hM,mul_comm _ M]
  exact h₀

theorem exact_score (hM : 0 < M) (hc : 0 < c) (h : G.total = c * M)
    (p : Corr X Y Bit Bit) (hp : p.IsProb) (hL : cost G p = c*L) :
    G.winProb p = 1-L/M := by
  classical
  rw [BinaryScore.cost_eq _ _ hp (h.symm ▸ (mul_pos hc hM).ne'),h,mul_assoc] at hL
  have h₀ := mul_left_cancel₀ hc.ne' hL
  field_simp
  linarith only [h₀]

theorem cap (hM : 0 < M) (hc : 0 < c) (h : G.total = c * M)
    (hq : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (S : QStrategy X Y Bit Bit ι κ), c*L ≤ cost G S.corr) :
    G.qValue ≤ 1-L/M := by
  refine G.qValue_le ?_ (fun _ _ _ _ _ _ S =>
    ceiling G _ _ _ hM hc h S.corr S.corr_isProb (hq _ _ S))
  let S := QStrategy.ofDet (X:=X) (Y:=Y) (fun _ => (0:Bit)) (fun _ => (0:Bit))
  exact (G.winProb_nonneg S.corr_isProb).trans (ceiling G _ _ _ hM hc h
    S.corr S.corr_isProb (hq _ _ S))

#print axioms ceiling
#print axioms exact_score
#print axioms cap
end MIPStar.Connes.PinScore
