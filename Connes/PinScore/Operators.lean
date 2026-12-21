import Connes.PinScore.Pack
import Connes.PinScore.Projection
import Connes.PinScore.Weighted
import Connes.PinScore.Distance

/-! The binary checks as state probabilities of commuting effects. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore
open scoped ComplexOrder

variable {l w : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : CoStrategy (Slot l w) (Slot l w) Bit Bit H)

theorem complements (f : Bit → H →L[ℂ] H) (h : ∑ i, f i = 1) (a : Bit) :
    f (opp a) = 1 - f a := by
  rw [← h]
  fin_cases a <;> norm_num [Bit,Fin.sum_univ_two,opp]

theorem left_opp (x : Slot l w) (a : Bit) :
    S.alice x (opp a) = 1 - S.alice x a := complements _ (S.alice_sum x) a

theorem right_opp (x : Slot l w) (a : Bit) :
    S.bob x (opp a) = 1 - S.bob x a := complements _ (S.bob_sum x) a

theorem left_fx (x : Slot l w) (a : Bit) : Effect (S.alice x a) :=
  ⟨S.alice_pos _ _,by rw [← left_opp]; exact S.alice_pos _ _⟩

theorem right_fx (x : Slot l w) (a : Bit) : Effect (S.bob x a) :=
  ⟨S.bob_pos _ _,by rw [← right_opp]; exact S.bob_pos _ _⟩

theorem observation (x y : Slot l w) (a b : Bit) :
    S.corr x y a b = pair (S.alice x a) (S.bob y b) S.ψ :=
  EventScore.corr_dot _ _ _ _ _

theorem penalty (x : Slot l w) (a : Bit) :
    disagrees S.corr x a = mismatch (S.alice x a) (S.bob x a) S.ψ := by
  simp only [disagrees,observation,mismatch,left_opp,right_opp]

theorem no (x y : Slot l w) :
    S.corr x y 1 0 + S.corr x y 1 1 = 1-dprod (S.alice x 0 S.ψ) S.ψ := by
  have h := EventScore.corr_l S x y (opp 0)
  rw [left_opp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    dot_sub',dprod_self,S.norm_ψ,one_pow] at h
  rw [Fin.sum_univ_two] at h
  exact h

#print axioms complements
#print axioms left_fx
#print axioms right_fx
#print axioms observation
#print axioms penalty
#print axioms no
end MIPStar.Connes.PinScore
