import Connes.GapFormal.FactorsStep

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Ordered conditional averages. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped MatrixOrder
set_option maxHeartbeats 1000000

variable {ι κ K : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  (G : ∀ i, Game (X i) (Y i) (A i) (B i)) {i : Fin n}

/-- Hide the left questions in a list by averaging the last position first (lem:expose). -/
def firstFlag [∀ i, Nonempty (X i)] (l : List (Fin n)) (M : Sample X Y → Op ι) :=
  l.foldr (eraseL G) M

/-- Hide the right questions in a list by averaging the first position first (lem:expose). -/
def lastFlag [∀ i, Nonempty (Y i)] (l : List (Fin n)) (N : Sample X Y → Op κ) :=
  l.foldl (fun H i => eraseR G i H) N

variable {M : Sample X Y → Op ι} {N : Sample X Y → Op κ}

/-- The first flag preserves left dependence outside the erased list (lem:expose). -/
lemma LeftAt.first [∀ i, Nonempty (X i)] (l : List (Fin n)) (h : LeftAt i M) (hi : i ∉ l) :
    LeftAt i (firstFlag G l M) := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    exact (ih hi.2).erase G hi.1

/-- Left erasure commutes with summing a decomposition (lem:expose). -/
lemma erased_sumL [∀ i, Nonempty (X i)] [Fintype K]
    (i : Fin n) (m : K → Sample X Y → Op ι) (h : ∀ z, ∑ k, m k z = M z)
    (z : Sample X Y) : ∑ k, eraseL G i (m k) z = eraseL G i M z := by
  simp only [eraseL, mix_sum, h]

/-- Right erasure commutes with summing a decomposition (lem:expose). -/
lemma erased_sumR [∀ i, Nonempty (Y i)] [Fintype K]
    (i : Fin n) (m : K → Sample X Y → Op κ) (h : ∀ z, ∑ k, m k z = N z)
    (z : Sample X Y) : ∑ k, eraseR G i (m k) z = eraseR G i N z := by
  simp only [eraseR, mix_sum, h]

/-- Summation commutes with the successive left erasures (lem:expose). -/
lemma first_sum [∀ i, Nonempty (X i)] [Fintype K] (l : List (Fin n))
    (m : K → Sample X Y → Op ι) (h : ∀ z, ∑ k, m k z = M z)
    (z : Sample X Y) : ∑ k, firstFlag G l (m k) z = firstFlag G l M z := by
  induction l generalizing z with
  | nil => exact h z
  | cons i l ih =>
    exact erased_sumL G i (fun k => firstFlag G l (m k)) ih z

/-- Summation commutes with the successive right erasures (lem:expose). -/
lemma last_sum [∀ i, Nonempty (Y i)] [Fintype K] (l : List (Fin n))
    (m : K → Sample X Y → Op κ) (h : ∀ z, ∑ k, m k z = N z)
    (z : Sample X Y) : ∑ k, lastFlag G l (m k) z = lastFlag G l N z := by
  induction l generalizing m N with
  | nil => exact h z
  | cons i l ih =>
    exact ih (fun k => eraseR G i (m k)) (erased_sumR G i m h)

/-- Successive left averages preserve the identity (lem:expose). -/
lemma first_one [∀ i, Nonempty (X i)] [DecidableEq ι] (l : List (Fin n)) :
    firstFlag G l (fun _ => (1 : Op ι)) = fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change eraseL G i (firstFlag G l _) = _
    rw [ih]
    funext z
    rw [eraseL, mix, ← sum_smul, leftLaw, posterior_total, one_smul]

/-- Successive right averages preserve the identity (lem:expose). -/
lemma last_one [∀ i, Nonempty (Y i)] [DecidableEq κ] (l : List (Fin n)) :
    lastFlag G l (fun _ => (1 : Op κ)) = fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi : eraseR G i (fun _ => (1 : Op κ)) = fun _ => 1 := by
      funext z
      rw [eraseR, mix, ← sum_smul, rightLaw, posterior_total, one_smul]
    change lastFlag G l (eraseR G i _) = _
    rw [hi, ih]

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [Fintype ι] [Fintype κ]

/-- The first flag of a positive family is positive (lem:expose). -/
lemma first_pos [DecidableEq ι] [∀ i, Nonempty (X i)] (l : List (Fin n)) (h : ∀ z, 0 ≤ M z) :
    ∀ z, 0 ≤ firstFlag G l M z := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro z
    exact mix_nn (left_nn (G i) _) _ fun _ => ih _

/-- A conditional right average preserves positivity (lem:expose). -/
lemma eraseR_pos [DecidableEq κ] [∀ i, Nonempty (Y i)] (h : ∀ z, 0 ≤ N z) :
    ∀ z, 0 ≤ eraseR G i N z := fun _ => mix_nn (right_nn (G i) _) _ fun _ => h _

/-- The last flag of a positive family is positive (lem:expose). -/
lemma last_pos [DecidableEq κ] [∀ i, Nonempty (Y i)] (l : List (Fin n)) (h : ∀ z, 0 ≤ N z) :
    ∀ z, 0 ≤ lastFlag G l N z := by
  induction l generalizing N with
  | nil => exact h
  | cons i l ih => exact ih (eraseR_pos G h)

variable (ψ : ι × κ → ℂ)

/-- Left averaging along the list preserves the joint expectation against a right family
(lem:expose). -/
lemma joint_first [∀ i, Nonempty (X i)] (ht : ∀ i, (G i).total ≠ 0) (l : List (Fin n))
    (M : Sample X Y → Op ι) (h : ∀ j ∈ l, RightAt j N) :
    joint G ψ (firstFlag G l M) N = joint G ψ M N := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact (joint_eraseL G ψ ht _ (h i (List.mem_cons_self ..))).trans
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Right averaging along the list preserves the joint expectation against a left family
(lem:expose). -/
lemma joint_last [∀ i, Nonempty (Y i)] (ht : ∀ i, (G i).total ≠ 0) (l : List (Fin n))
    (h : ∀ j ∈ l, LeftAt j M) (N : Sample X Y → Op κ) :
    joint G ψ M (lastFlag G l N) = joint G ψ M N := by
  induction l generalizing N with
  | nil => rfl
  | cons i l ih =>
    exact (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) (eraseR G i N)).trans
      (joint_eraseR G ψ ht (h i (List.mem_cons_self ..)) N)

/-- Left averaging outside the tested coordinate preserves its expected loss (lem:expose). -/
lemma miss_first [∀ i, Nonempty (X i)] (ht : ∀ i, (G i).total ≠ 0) (l : List (Fin n)) (hi : i ∉ l)
    (e : A i → Sample X Y → Op ι) (f : B i → Sample X Y → Op κ)
    (h : ∀ j ∈ l, ∀ b, RightAt j (f b)) :
    miss G ψ i (fun a => firstFlag G l (e a)) f = miss G ψ i e f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    exact (miss_eraseL G ψ ht (Ne.symm hi.1) (fun a => firstFlag G l (e a)) f
      (h j (List.mem_cons_self ..))).trans
      (ih hi.2 fun k hk => h k (List.mem_cons_of_mem _ hk))

#print axioms joint_first
#print axioms joint_last
#print axioms miss_first

end MIPStar.GapFormal.Independent
