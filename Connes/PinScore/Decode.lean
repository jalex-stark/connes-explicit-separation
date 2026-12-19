import Connes.PinScore.Setup

/-! Measure the key projection, then the binary row only on the active branch. -/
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

noncomputable def trit (P U : POVM Bit ι) (h : P.IsProjective) (a : Bit) : POVM J ι where
  E := ![P.E a * U.E 0 * P.E a,P.E a * U.E 1 * P.E a,1 - P.E a]
  posSemidef i := by
    have e := (P.posSemidef a).isHermitian.eq
    fin_cases i
    · exact (show (P.E a * U.E 0 * P.E a).PosSemidef from by
        simpa only [e] using (U.posSemidef 0).conjTranspose_mul_mul_same (P.E a))
    · exact (show (P.E a * U.E 1 * P.E a).PosSemidef from by
        simpa only [e] using (U.posSemidef 1).conjTranspose_mul_mul_same (P.E a))
    · have hh := P.sum_eq_one
      rw [Fin.sum_univ_two] at hh
      change (1-P.E a).PosSemidef
      rw [← hh]
      fin_cases a <;> simp [P.posSemidef]
  sum_eq_one := by
    have hu := U.sum_eq_one
    rw [Fin.sum_univ_two] at hu
    rw [Fin.sum_univ_succ,Fin.sum_univ_two]
    change P.E a * U.E 0 * P.E a + (P.E a * U.E 1 * P.E a + (1 - P.E a)) = _
    rw [← add_assoc,← add_mul,← mul_add,hu,mul_one,h a,add_sub_cancel]

noncomputable def decode : QStrategy (Fin l) (Fin w) J K ι κ where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice i := trit (S.alice (yes (s i).key)) (S.alice (row i))
    (hS.1 (yes (s i).key)) (s i).key.2
  bob y := S.bob (.inl y)

#print axioms trit
#print axioms decode
end MIPStar.Connes.PinScore
