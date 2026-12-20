import Connes.GapFormal.Erase

/-! Dinur/paper/power.tex, lem:expose. The first flag keeps all right questions of
the list, the last all left questions. Intermediate flags peel the list from its head. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped MatrixOrder
set_option maxHeartbeats 1000000

variable {n : ℕ} {X Y A B ι κ K : Type} [Fintype X] [Fintype Y]
  (G : Game X Y A B) {i : Fin n}

/-- Hide the left questions in a list by averaging the last position first (lem:expose). -/
def firstFlag [Nonempty X] (l : List (Fin n)) (M : Sample n X Y → Op ι) :=
  l.foldr (eraseL G) M

/-- Hide the right questions in a list by averaging the first position first (lem:expose). -/
def lastFlag [Nonempty Y] (l : List (Fin n)) (N : Sample n X Y → Op κ) :=
  l.foldl (fun H i => eraseR G i H) N

variable {M : Sample n X Y → Op ι} {N : Sample n X Y → Op κ}

/-- The initial flag keeps left dependence outside the erased list (lem:expose). -/
lemma LeftAt.first [Nonempty X] (l : List (Fin n)) (h : LeftAt i M) (hi : i ∉ l) :
    LeftAt i (firstFlag G l M) := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    exact (ih hi.2).erase G hi.1

/-- Erasing a left coordinate commutes with summing a refinement (lem:expose). -/
lemma erased_sumL [Nonempty X] [Fintype K]
    (i : Fin n) (m : K → Sample n X Y → Op ι) (h : ∀ z, ∑ k, m k z = M z)
    (z : Sample n X Y) : ∑ k, eraseL G i (m k) z = eraseL G i M z := by
  simp only [eraseL, mix_sum, h]

/-- Erasing a right coordinate commutes with summing a refinement (lem:expose). -/
lemma erased_sumR [Nonempty Y] [Fintype K]
    (i : Fin n) (m : K → Sample n X Y → Op κ) (h : ∀ z, ∑ k, m k z = N z)
    (z : Sample n X Y) : ∑ k, eraseR G i (m k) z = eraseR G i N z := by
  simp only [eraseR, mix_sum, h]

/-- The first flag preserves the sum of a refinement (lem:expose). -/
lemma first_sum [Nonempty X] [Fintype K] (l : List (Fin n))
    (m : K → Sample n X Y → Op ι) (h : ∀ z, ∑ k, m k z = M z)
    (z : Sample n X Y) : ∑ k, firstFlag G l (m k) z = firstFlag G l M z := by
  induction l generalizing z with
  | nil => exact h z
  | cons i l ih =>
    exact erased_sumL G i (fun k => firstFlag G l (m k)) ih z

/-- The last flag preserves the sum of a refinement (lem:expose). -/
lemma last_sum [Nonempty Y] [Fintype K] (l : List (Fin n))
    (m : K → Sample n X Y → Op κ) (h : ∀ z, ∑ k, m k z = N z)
    (z : Sample n X Y) : ∑ k, lastFlag G l (m k) z = lastFlag G l N z := by
  induction l generalizing m N with
  | nil => exact h z
  | cons i l ih =>
    exact ih (fun k => eraseR G i (m k)) (erased_sumR G i m h)

/-- The first flag preserves the identity effect (lem:expose). -/
lemma first_one [Nonempty X] [DecidableEq ι] (l : List (Fin n)) :
    firstFlag G l (fun _ => (1 : Op ι)) = fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change eraseL G i (firstFlag G l _) = _
    rw [ih]
    funext z
    rw [eraseL, mix, ← sum_smul, leftLaw, posterior_total, one_smul]

/-- The last flag preserves the identity effect (lem:expose). -/
lemma last_one [Nonempty Y] [DecidableEq κ] (l : List (Fin n)) :
    lastFlag G l (fun _ => (1 : Op κ)) = fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi : eraseR G i (fun _ => (1 : Op κ)) = fun _ => 1 := by
      funext z
      rw [eraseR, mix, ← sum_smul, rightLaw, posterior_total, one_smul]
    change lastFlag G l (eraseR G i _) = _
    rw [hi, ih]

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

/-- A positive left effect stays positive at the first flag (lem:expose). -/
lemma first_pos [DecidableEq ι] [Nonempty X] (l : List (Fin n)) (h : ∀ z, 0 ≤ M z) :
    ∀ z, 0 ≤ firstFlag G l M z := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro z
    exact mix_nn (left_nn G _) _ fun _ => ih _

/-- Erasing a right coordinate preserves positivity (lem:expose). -/
lemma eraseR_pos [DecidableEq κ] [Nonempty Y] (h : ∀ z, 0 ≤ N z) :
    ∀ z, 0 ≤ eraseR G i N z := fun _ => mix_nn (right_nn G _) _ fun _ => h _

/-- A positive right effect stays positive at the last flag (lem:expose). -/
lemma last_pos [DecidableEq κ] [Nonempty Y] (l : List (Fin n)) (h : ∀ z, 0 ≤ N z) :
    ∀ z, 0 ≤ lastFlag G l N z := by
  induction l generalizing N with
  | nil => exact h
  | cons i l ih => exact ih (eraseR_pos G h)

variable (ψ : ι × κ → ℂ)

/-- The first flag preserves the average joint mass (lem:expose). -/
lemma joint_first [Nonempty X] (ht : G.total ≠ 0) (l : List (Fin n))
    (M : Sample n X Y → Op ι) (h : ∀ j ∈ l, RightAt j N) :
    joint G ψ (firstFlag G l M) N = joint G ψ M N := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact (joint_eraseL G ψ ht _ (h i (List.mem_cons_self ..))).trans
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- The last flag preserves the average joint mass (lem:expose). -/
lemma joint_last [Nonempty Y] (ht : G.total ≠ 0) (l : List (Fin n))
    (h : ∀ j ∈ l, LeftAt j M) (N : Sample n X Y → Op κ) :
    joint G ψ M (lastFlag G l N) = joint G ψ M N := by
  induction l generalizing N with
  | nil => rfl
  | cons i l ih =>
    exact (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) (eraseR G i N)).trans
      (joint_eraseR G ψ ht (h i (List.mem_cons_self ..)) N)

/-- The first flag preserves the loss at a position outside the list (lem:expose). -/
lemma miss_first [Nonempty X] (ht : G.total ≠ 0) (l : List (Fin n)) (hi : i ∉ l)
    (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ)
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
end MIPStar.GapFormal
