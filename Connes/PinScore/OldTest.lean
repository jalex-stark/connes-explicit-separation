import Connes.PinScore.Tensor
import Connes.PinScore.Rows

/-! The old primary and secondary losses are recovered with their original orientations. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open Matrix
open scoped Kronecker ComplexOrder InnerProductSpace

variable {l w : ℕ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (S : QStrategy (Slot l w) (Slot l w) Bit Bit ι κ) (hS : S.IsProjective)
variable (s : Scheme l w)

theorem evaluate (i : Fin l) (y : Fin w) (a : J) (b : K) :
    (decode S hS s).corr i y a b =
      pair ((decode S hS s).toCo.alice i a) (S.toCo.bob (.inl y) b) S.toCo.ψ := by
  rw [← QStrategy.corr_toCo,EventScore.corr_dot]
  rfl

theorem add_left (U V R : EuclideanSpace ℂ (ι × κ) →L[ℂ] EuclideanSpace ℂ (ι × κ))
    (ψ : EuclideanSpace ℂ (ι × κ)) : pair U R ψ + pair V R ψ = pair (U+V) R ψ := by
  simp [pair,BinaryScore.dprod]

theorem primary_loss (i : Fin l) : primaryLoss s (decode S hS s).corr i =
    mismatch (S.toCo.alice (yes (s i).key) (s i).key.2)
      (S.toCo.bob (yes (s i).key) (s i).key.2) S.toCo.ψ := by
  rw [primary_eq,evaluate,evaluate,evaluate,add_left,active_sum,inactive,right_opp]
  rfl

theorem secondary_loss (i : Fin l) (t : Pin w) :
    secondaryLoss (decode S hS s).corr i t =
      let P := S.toCo.alice (yes (s i).key) (s i).key.2
      let U := S.toCo.alice (row i) 0
      let Q := S.toCo.bob (yes t) t.2
      pair (P*U*P) (1-Q) S.toCo.ψ + pair (P*(1-U)*P) Q S.toCo.ψ := by
  rw [secondary_eq,evaluate,evaluate,active_zero,active_one,right_opp]
  rfl

#print axioms primary_loss
#print axioms secondary_loss
end MIPStar.Connes.PinScore
