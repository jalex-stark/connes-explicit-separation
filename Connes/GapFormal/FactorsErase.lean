import Connes.GapFormal.FactorsSample

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Coordinatewise conditional erasure. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
variable {ι κ D : Type} {i j : Fin n}
/-- At this coordinate only the left input is used (lem:expose). -/
def LeftAt (i : Fin n) (f : Sample X Y → D) : Prop :=
  ∀ z x y y', f (update z i (x,y)) = f (update z i (x,y'))

/-- At this coordinate only the right input is used (lem:expose). -/
def RightAt (i : Fin n) (f : Sample X Y → D) : Prop :=
  ∀ z x x' y, f (update z i (x,y)) = f (update z i (x',y))

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] (G : ∀ i, Game (X i) (Y i) (A i) (B i))

/-- Retain the right question at i and average over the left one (lem:expose). -/
def eraseL [∀ i, Nonempty (X i)] (i : Fin n) (M : Sample X Y → Op ι) (z : Sample X Y) :=
  mix (leftLaw (G i) (z i).2) (fun x => M (update z i (x,(z i).2)))

/-- Retain the left question at i and average over the right one (lem:expose). -/
def eraseR [∀ i, Nonempty (Y i)] (i : Fin n) (N : Sample X Y → Op κ) (z : Sample X Y) :=
  mix (rightLaw (G i) (z i).1) (fun y => N (update z i ((z i).1,y)))

variable {M : Sample X Y → Op ι} {N : Sample X Y → Op κ}

/-- Erasing another coordinate preserves dependence on the left question here (lem:expose). -/
lemma LeftAt.erase [∀ i, Nonempty (X i)] (h : LeftAt i M) (hne : i ≠ j) :
    LeftAt i (eraseL G j M) := by
  intro z x y y'
  simp only [eraseL, update_of_ne hne.symm, update_comm hne]
  exact congrArg _ (funext fun _ => h _ _ _ _)

/-- Erasing another coordinate preserves dependence on the right question here (lem:expose). -/
lemma RightAt.erase [∀ i, Nonempty (Y i)] (h : RightAt i N) (hne : i ≠ j) :
    RightAt i (eraseR G j N) := by
  intro z x x' y
  simp only [eraseR, update_of_ne hne.symm, update_comm hne]
  exact congrArg _ (funext fun _ => h _ _ _ _)

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [Fintype ι] [Fintype κ] (ψ : ι × κ → ℂ)

/-- The shared mass of a pair of outcome effects, before summing over matching labels
(lem:expose). -/
def joint (M : Sample X Y → Op ι) (N : Sample X Y → Op κ) : ℝ :=
  expect G fun z => pair ψ (M z) (N z)

/-- Average out the left question when the other operator sees only the right question
(lem:expose). -/
lemma joint_eraseL [∀ i, Nonempty (X i)] (ht : ∀ i, (G i).total ≠ 0) (M : Sample X Y → Op ι)
    (h : RightAt i N) : joint G ψ (eraseL G i M) N = joint G ψ M N := by
  unfold joint
  rw [← resample G ht i, ← resample G ht i (fun z => pair ψ (M z) (N z))]
  apply congrArg (expect G)
  funext z
  rw [← reaverage_left (G i) (fun x y => pair ψ (M (update z i (x,y))) (N (update z i (x,y))))]
  simp only [eraseL, update_self, update_idem, pair_mix_l]
  apply congrArg (avg (G i))
  funext x y
  exact sum_congr rfl fun a _ => by rw [h z x a y]

/-- Average out the right question when the other operator sees only the left question
(lem:expose). -/
lemma joint_eraseR [∀ i, Nonempty (Y i)] (ht : ∀ i, (G i).total ≠ 0) (h : LeftAt i M)
    (N : Sample X Y → Op κ) : joint G ψ M (eraseR G i N) = joint G ψ M N := by
  unfold joint
  rw [← resample G ht i, ← resample G ht i (fun z => pair ψ (M z) (N z))]
  apply congrArg (expect G)
  funext z
  rw [← reaverage_right (G i) (fun x y => pair ψ (M (update z i (x,y))) (N (update z i (x,y))))]
  simp only [eraseR, update_self, update_idem, pair_mix_r]
  apply congrArg (avg (G i))
  funext x y
  exact sum_congr rfl fun b _ => by rw [h z x y b]

/-- One rejected cell of a fresh comparison, with effects indexed by its answers (lem:expose). -/
def miss (i : Fin n) (e : A i → Sample X Y → Op ι) (f : B i → Sample X Y → Op κ) :=
  expect G fun z => ∑ a, ∑ b, if (G i).V (z i).1 (z i).2 a b then 0 else pair ψ (e a z) (f b z)

/-- A left erasure off the tested coordinate preserves its expected loss (lem:expose). -/
lemma miss_eraseL [∀ i, Nonempty (X i)] (ht : ∀ i, (G i).total ≠ 0) (hne : j ≠ i)
    (e : A i → Sample X Y → Op ι) (f : B i → Sample X Y → Op κ) (h : ∀ b, RightAt j (f b)) :
    miss G ψ i (fun a => eraseL G j (e a)) f = miss G ψ i e f := by
  simp only [miss, expect_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  let N' := fun z : Sample X Y => if (G i).V (z i).1 (z i).2 a b then 0 else f b z
  have hn : RightAt j N' := by
    intro z x x' y
    simp only [N', update_of_ne hne.symm, h b z x x' y]
  have he (M' : Sample X Y → Op ι) :
      joint G ψ M' N' = expect G (fun z =>
        if (G i).V (z i).1 (z i).2 a b then 0 else pair ψ (M' z) (f b z)) := by
    unfold joint
    apply congrArg (expect G)
    funext z
    unfold N'
    split <;> simp [pair]
  rw [← he, ← he, joint_eraseL G ψ ht _ hn]

/-- A right erasure off the tested coordinate preserves its expected loss (lem:expose). -/
lemma miss_eraseR [∀ i, Nonempty (Y i)] (ht : ∀ i, (G i).total ≠ 0) (hne : j ≠ i)
    (e : A i → Sample X Y → Op ι) (f : B i → Sample X Y → Op κ) (h : ∀ a, LeftAt j (e a)) :
    miss G ψ i e (fun b => eraseR G j (f b)) = miss G ψ i e f := by
  simp only [miss, expect_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  let M' := fun z : Sample X Y => if (G i).V (z i).1 (z i).2 a b then 0 else e a z
  have hm : LeftAt j M' := by
    intro z x y y'
    simp only [M', update_of_ne hne.symm, h a z x y y']
  have he (N' : Sample X Y → Op κ) :
      joint G ψ M' N' = expect G (fun z =>
        if (G i).V (z i).1 (z i).2 a b then 0 else pair ψ (e a z) (N' z)) := by
    unfold joint
    apply congrArg (expect G)
    funext z
    unfold M'
    split <;> simp [pair]
  rw [← he, ← he, joint_eraseR G ψ ht hm]

#print axioms joint_eraseL
#print axioms miss_eraseR

end MIPStar.GapFormal.Independent
