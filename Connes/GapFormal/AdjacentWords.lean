import Connes.GapFormal.SourceResult

/-! Dinur/paper/costdirections.tex eq:capacity and costterminal.tex.
Count admissible exponent vectors by fixing the first exponent. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

namespace Adjacent

/-- Bound the first exponent by m and every adjacent sum by fourteen (eq:capacity). -/
def fits {n : ℕ} (m : ℕ) (a : Fin n → Fin 15) :=
  (∀ i : Fin n, i.val = 0 → (a i).val ≤ m) ∧
    ∀ i j, i.val+1 = j.val → (a i).val+(a j).val ≤ 14

/-- Exponent words satisfying the initial and adjacency bounds (eq:capacity). -/
abbrev Words (n m : ℕ) := {a : Fin n → Fin 15 // fits m a}
/-- Number of admissible exponent words of length n (eq:capacity). -/
def size (n m : ℕ) := Fintype.card (Words n m)

variable {n m : ℕ}
/-- Peel off the first exponent and update the bound on the tail (eq:capacity). -/
lemma cut (a : Fin (n+1) → Fin 15) : fits m a ↔
    (a 0).val ≤ m ∧ fits (14-(a 0).val) (Fin.tail a) := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h 0 rfl,?_,fun i j e => k i.succ j.succ (by simp [e])⟩
    intro i hi
    have h' := k 0 i.succ (by simp [hi])
    unfold Fin.tail
    omega
  · rintro ⟨h,r,k⟩
    refine ⟨fun i e => by rw [show i = 0 from Fin.ext e]; exact h,?_⟩
    intro i j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    refine Fin.cases ?_ (fun t => ?_) i
    · intro e
      have ht := r l (by simpa using e.symm)
      unfold Fin.tail at ht
      omega
    · intro e
      exact k t l (by simpa using e)

/-- Bijection from nonempty words to an initial exponent and its admissible tail (eq:capacity). -/
def uncons (h : m ≤ 14) : Words (n+1) m ≃ Σ i : Fin (m+1), Words n (14-i.val) where
  toFun a :=
    let t := (cut a.val).mp a.property
    ⟨⟨_,Nat.lt_succ_of_le t.1⟩,Fin.tail a.val,t.2⟩
  invFun b :=
    let x : Fin 15 := ⟨b.1.val,by omega⟩
    ⟨Fin.cons x b.2.val,(cut _).mpr (by
      simp only [Fin.cons_zero,Fin.tail_cons]
      exact ⟨Nat.le_of_lt_succ b.1.isLt,b.2.property⟩)⟩
  left_inv a := Subtype.ext (Fin.cons_self_tail a.val)
  right_inv b := by
    rcases b with ⟨i,v⟩
    refine Sigma.ext rfl ?_
    refine heq_of_eq (Subtype.ext ?_)
    funext j
    dsimp only [Fin.tail]
    rw [Fin.cons_succ]

/-- Count admissible words by summing tail counts over the first exponent (eq:capacity). -/
lemma step (n : ℕ) (h : m ≤ 14) :
    size (n+1) m = ∑ i ∈ range (m+1), size n (14-i) := by
  rw [size,Fintype.card_congr (uncons h),Fintype.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun i => size n (14-i)) _

/-- For every initial bound there is a unique empty word (eq:capacity). -/
lemma initial (m : ℕ) : size 0 m = 1 := by
  have : Nonempty (Words 0 m) :=
    ⟨⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
  exact Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary _,fun _ => Subsingleton.elim _ _⟩

end Adjacent
#print axioms Adjacent.uncons
#print axioms Adjacent.step
#print axioms Adjacent.initial
end MIPStar.GapFormal.ScalePrice.Codes
