import Connes.PinScore.Board

/-! Swapping both players keeps the class of commuting and finite strategies. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Matrix
open scoped Kronecker ComplexOrder InnerProductSpace

variable {l w : ℕ}

def reverse (p : Sheet l w) : Sheet l w := fun x y a b => p y x b a

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def swapCo (S : CoStrategy (Slot l w) (Slot l w) Bit Bit H) :
    CoStrategy (Slot l w) (Slot l w) Bit Bit H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice := S.bob
  bob := S.alice
  alice_pos := S.bob_pos
  bob_pos := S.alice_pos
  alice_sum := S.bob_sum
  bob_sum := S.alice_sum
  comm _ _ _ _ := (S.comm _ _ _ _).symm

theorem swapCo_corr (S : CoStrategy (Slot l w) (Slot l w) Bit Bit H) :
    (swapCo S).corr = reverse S.corr := by
  funext x y a b
  exact congrArg (fun T : H →L[ℂ] H => (inner ℂ S.ψ (T S.ψ)).re) (S.comm y x b a).symm

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable (Q : QStrategy (Slot l w) (Slot l w) Bit Bit ι κ)

noncomputable def swapQ : QStrategy (Slot l w) (Slot l w) Bit Bit κ ι where
  ψ := Q.ψ ∘ Prod.swap
  norm_ψ := by
    simp only [dotProduct,Function.comp_apply,Pi.star_apply]
    exact ((Equiv.prodComm κ ι).sum_comp (fun z => star (Q.ψ z)*Q.ψ z)).trans Q.norm_ψ
  alice := Q.bob
  bob := Q.alice

theorem swapQ_corr : (swapQ Q).corr = reverse Q.corr := by
  funext x y a b
  let U := (Q.alice y).E b
  let V := (Q.bob x).E a
  have h : (U ⊗ₖ V).submatrix (Equiv.prodComm ι κ).symm (Equiv.prodComm ι κ).symm = V ⊗ₖ U := by
    ext z t
    simp only [submatrix_apply,kroneckerMap_apply]
    exact mul_comm _ _
  have k := star_dotProduct_submatrix_mulVec (U ⊗ₖ V) (Equiv.prodComm ι κ) Q.ψ
  rw [h] at k
  exact congrArg Complex.re k

#print axioms swapCo_corr
#print axioms swapQ_corr
end MIPStar.Connes.PinScore
