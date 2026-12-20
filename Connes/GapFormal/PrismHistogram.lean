import Connes.GapFormal.PrismDelete

/-! Dinur/paper/costreuse.tex. A list with prescribed multiplicities.
Use ordered distinct slots, including equal outputs at distinct slots. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Desired multiplicity of each surviving residue (sec:reuse). -/
abbrev Values := Survivor → ℕ
/-- A twelve-entry list of surviving residues (sec:reuse). -/
abbrev Row := Slot → Survivor
/-- Multiplicity of a residue in one list (sec:reuse). -/
def count (w : Row) (x : Survivor) : ℝ := ∑ i, if w i = x then 1 else 0

/-- Count distinct ordered slots with a prescribed pair of values (sec:reuse). -/
def off (w : Row) (x y : Survivor) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else if w i = x ∧ w j = y then 1 else 0

/-- Ordered-pair count from multiplicities after removing equal slot indices (sec:reuse). -/
def charge (n : Values) (x y : Survivor) : ℝ :=
  (n x:ℝ)*n y - if x = y then (n x:ℝ) else 0

/-- Realize any histogram of total mass twelve by a list (sec:reuse). -/
theorem histogram (n : Values) (h : ∑ x, n x = 12) :
    ∃ w : Row, ∀ x, count w x = n x := by
  let T := Σ x, Fin (n x)
  have k : Fintype.card Slot = Fintype.card T := by
    simp only [T,Fintype.card_sigma,Fintype.card_fin,h]
  let e := Fintype.equivOfCardEq k
  refine ⟨fun i => (e i).1,fun x => ?_⟩
  rw [count,Equiv.sum_comp e (fun t => if t.1 = x then (1:ℝ) else 0),Fintype.sum_sigma]
  rw [sum_eq_single x]
  · simp only [if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  · intro y _ ne; simp only [if_neg ne,sum_const_zero]
  · simp

/-- The same-slot correction subtracts one copy of the diagonal multiplicity (sec:reuse). -/
lemma off_eq (w : Row) (x y : Survivor) :
    off w x y = count w x*count w y - if x = y then count w x else 0 := by
  have h (i : Slot) :
      (∑ j, if i = j then (0:ℝ) else if w i = x ∧ w j = y then 1 else 0) =
      (if w i = x then 1 else 0)*count w y -
        (if x = y then (if w i = x then 1 else 0) else 0) := by
    have k (j : Slot) : (if i = j then (0:ℝ) else if w i = x ∧ w j = y then 1 else 0) =
        (if w i = x then 1 else 0)*(if w j = y then 1 else 0) -
          if i = j then (if x = y then (if w i = x then 1 else 0) else 0) else 0 := by
      by_cases b : i = j
      · subst j; by_cases a : w i = x <;> simp [a]
      · by_cases a : w i = x <;> simp [a,b]
    simp_rw [k]
    rw [sum_sub_distrib,← Finset.mul_sum,sum_ite_eq,if_pos (mem_univ _)]
    rfl
  simp only [off,h,sum_sub_distrib,← Finset.sum_mul,← ite_sum_zero,count]

/-- Realize the full ordered-pair count matrix of the histogram (sec:reuse). -/
theorem realize (n : Values) (h : ∑ x, n x = 12) :
    ∃ w : Row, ∀ x y, off w x y = charge n x y := by
  obtain ⟨w,k⟩ := histogram n h
  exact ⟨w,fun x y => by rw [off_eq,k,k,charge]⟩

#print axioms histogram
#print axioms off_eq
#print axioms realize
end MIPStar.GapFormal.ScalePrice.Prism
