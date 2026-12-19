import Connes.PinScore.Test

/-! Small computable checks for each row, each oriented question pair and each signed label. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)

def localCheck := (List.finRange l).all fun i =>
  decide ((s i).tests ≠ []) &&
  (s i).tests.all (fun t => decide (sign s i t.1 = t.2))

def directed (L : List (Fin w × Fin w)) :=
  L.all fun z => decide (z.1 ≠ z.2 ∧ z.swap ∉ L)

theorem validate (c : ∀ i : Fin l, i ≠ i+1 ∧ i+1+1 ≠ i)
    (h : localCheck s = true) (u : (labels s).Nodup)
    (a : directed (touched s) = true) : Ready s := by
  simp only [localCheck,List.all_eq_true,List.mem_finRange,forall_const,
    Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨c, fun i => (h i).1, fun i => (h i).2,u,
    fun z hz => of_decide_eq_true (List.all_eq_true.mp a z hz)⟩

#print axioms validate
end MIPStar.Connes.PinScore
