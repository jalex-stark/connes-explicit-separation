import Connes.PinScore.Source

/-! Loss accounting for active and inactive answers in one source row. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)

variable {l w : ℕ}
variable (s : Scheme l w)

variable (p : Answer l w)

noncomputable def primaryLoss (i : Fin l) :=
  old p ⟨i,(s i).key.1,primary (s i).key.2⟩

noncomputable def secondaryLoss (i : Fin l) (t : Pin w) :=
  old p ⟨i,t.1,secondary t.2⟩

theorem primary_eq (i : Fin l) : primaryLoss s p i =
    p i (s i).key.1 0 (opp (s i).key.2) +
      p i (s i).key.1 1 (opp (s i).key.2) + p i (s i).key.1 2 (s i).key.2 := by
  unfold primaryLoss old reject
  generalize (s i).key.2 = a
  fin_cases a <;> norm_num [J,K,Fin.sum_univ_succ,primary,opp,Fin.sum_univ_two,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,add_assoc]

theorem secondary_eq (i : Fin l) (t : Pin w) :
    secondaryLoss p i t = p i t.1 0 (opp t.2) + p i t.1 1 t.2 := by
  unfold secondaryLoss old reject
  generalize t.2 = a
  fin_cases a <;> norm_num [J,K,Fin.sum_univ_succ,secondary,opp,Fin.sum_univ_two,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,add_assoc]

theorem primary_nonneg (h : p.IsProb) (i : Fin l) : 0 ≤ primaryLoss s p i := by
  rw [primary_eq]
  exact add_nonneg (add_nonneg (h.nonneg _ _ _ _) (h.nonneg _ _ _ _)) (h.nonneg _ _ _ _)

theorem sum_row (i : Fin l) : ((line i (s i)).map (old p)).sum =
    primaryLoss s p i + ((s i).tests.map (secondaryLoss p i)).sum := by
  rw [line,List.map_cons,List.sum_cons,List.map_map]
  rfl

#print axioms primary_eq
#print axioms secondary_eq
#print axioms sum_row
end MIPStar.Connes.PinScore
