import Connes.GapFormal.SumGrid

/-! Dinur/paper/costtranscript.tex sec:sums. The true polynomial
at a prefix depends only on that prefix, even on a failed label. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.SumTest
open Wire Finset Polynomial
open scoped Polynomial
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

variable (E : Fin 15 ↪ F) (j : Fin 18) (z : Point F) (v : Rest j.succ)

/-- Extend the known prefix by zero outside its visible part (sec:sums). -/
def previous (j : Fin 18) (u : Past F j) : Point F :=
  fun i => if h : i.val < j.val then u ⟨i.val,h⟩ else 0

/-- Insert a current field value between the visible past and a fixed grid suffix (sec:sums). -/
def replace (u : Past F j) (v : Rest j.succ) (t : F) :=
  Function.update (fill E j.succ (previous j u) v) j t

/-- Using the current challenge gives the next filled point (sec:sums). -/
lemma next_fill :
    replace E j (past j z) v (z j) = fill E j.succ z v := by
  funext i
  by_cases e : i = j
  · subst i
    simp [replace,fill]
  rw [replace,Function.update_of_ne e]
  unfold fill
  simp only [Fin.val_succ]
  split
  · rfl
  · have h : i.val < j.val := by omega
    simp only [previous,dif_pos h,past]

/-- Using the next grid index gives the previous filled point (sec:sums). -/
lemma prev_fill (a : Fin 15) :
    fill E j.castSucc z (combine j a v) = replace E j (past j z) v (E a) := by
  funext i
  by_cases e : i = j
  · subst i
    simp [replace,fill,combine]
  rw [replace,Function.update_of_ne e]
  by_cases h : i.val < j.val
  · have t : ¬ j.val+1 ≤ i.val := by omega
    simp only [fill,Fin.val_castSucc,Fin.val_succ,dif_neg t,dif_neg (not_le.mpr h),
      previous,dif_pos h,past]
  · have m : j.val < i.val := by omega
    simp only [fill,Fin.val_castSucc,Fin.val_succ,dif_pos m.le,
      dif_pos (show j.val+1 ≤ i.val from m),combine]

variable (f : Point F → F)
/-- Univariate stage sum at a fixed visible prefix (sec:sums). -/
def partialAt (u : Past F j) (t : F) := ∑ v : Rest j.succ, f (replace E j u v t)

/-- Evaluate the stage polynomial at the challenge to recover the next claim (sec:sums). -/
lemma current : claims E f z j.succ = partialAt E j f (past j z) (z j) := by
  simp only [claims,partialAt,next_fill]

/-- Sum the stage polynomial over the chosen nodes to recover the preceding claim (sec:sums). -/
lemma prior : claims E f z j.castSucc = ∑ i, partialAt E j f (past j z) (E i) := by
  rw [claims,← (peel j).sum_comp,Fintype.sum_prod_type]
  simp only [peel,Equiv.coe_fn_mk,prev_fill,partialAt]

/-- An individual degree bound of 56 suffices for the short stage report (sec:sums). -/
theorem reportable (u : Past F j) (h : Individual 56 f) :
    ∃ a : Report F, ∀ t, evalAt (n:=56) t a = partialAt E j f u t := by
  exact Degree.letters (Degree.sum
    (v:=fun v t => f (replace E j u v t)) (fun v => h j (fill E j.succ (previous j u) v)))

#print axioms current
#print axioms prior
#print axioms reportable
end MIPStar.GapFormal.ScalePrice.SumTest
