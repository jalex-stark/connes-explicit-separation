import Connes.GapFormal.Samples
import Connes.GapFormal.Branch

/-! Dinur/paper/power.tex, lem:expose. Replace one local question by the conditional
average given the opposite question. Only functions local on that coordinate are paired
with the changed effect. All tested questions can still be shared. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
set_option maxHeartbeats 800000

variable {n : ℕ} {X Y A B ι κ D : Type} {i j : Fin n}

/-- At this coordinate only the left input is used (lem:expose). -/
def LeftAt (i : Fin n) (f : Sample n X Y → D) : Prop :=
  ∀ z x y y', f (update z i (x,y)) = f (update z i (x,y'))

/-- At this coordinate only the right input is used (lem:expose). -/
def RightAt (i : Fin n) (f : Sample n X Y → D) : Prop :=
  ∀ z x x' y, f (update z i (x,y)) = f (update z i (x',y))

variable [Fintype X] [Fintype Y] (G : Game X Y A B)

/-- Retain the right question at i and average over the left one (lem:expose). -/
def eraseL [Nonempty X] (i : Fin n) (M : Sample n X Y → Op ι) (z : Sample n X Y) :=
  mix (leftLaw G (z i).2) (fun x => M (update z i (x,(z i).2)))

/-- Retain the left question at i and average over the right one (lem:expose). -/
def eraseR [Nonempty Y] (i : Fin n) (N : Sample n X Y → Op κ) (z : Sample n X Y) :=
  mix (rightLaw G (z i).1) (fun y => N (update z i ((z i).1,y)))

variable {M : Sample n X Y → Op ι} {N : Sample n X Y → Op κ}

/-- Erasing another left coordinate preserves left dependence at the chosen position
(lem:expose). -/
lemma LeftAt.erase [Nonempty X] (h : LeftAt i M) (hne : i ≠ j) :
    LeftAt i (eraseL G j M) := by
  intro z x y y'
  simp only [eraseL, update_of_ne hne.symm, update_comm hne]
  exact congrArg _ (funext fun _ => h _ _ _ _)

/-- Erasing another right coordinate preserves right dependence at the chosen position
(lem:expose). -/
lemma RightAt.erase [Nonempty Y] (h : RightAt i N) (hne : i ≠ j) :
    RightAt i (eraseR G j N) := by
  intro z x x' y
  simp only [eraseR, update_of_ne hne.symm, update_comm hne]
  exact congrArg _ (funext fun _ => h _ _ _ _)

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (ψ : ι × κ → ℂ)

/-- The shared mass of a pair of outcome effects, before summing over matching labels
(lem:expose). -/
def joint (M : Sample n X Y → Op ι) (N : Sample n X Y → Op κ) : ℝ :=
  expect G fun z => pair ψ (M z) (N z)

/-- Averaging the left effect given the right question preserves the joint mass (lem:expose). -/
lemma joint_eraseL [Nonempty X] (ht : G.total ≠ 0) (M : Sample n X Y → Op ι)
    (h : RightAt i N) : joint G ψ (eraseL G i M) N = joint G ψ M N := by
  unfold joint
  rw [← resample G ht i, ← resample G ht i (fun z => pair ψ (M z) (N z))]
  apply congrArg (expect G)
  funext z
  rw [← reaverage_left G (fun x y => pair ψ (M (update z i (x,y))) (N (update z i (x,y))))]
  simp only [eraseL, update_self, update_idem, pair_mix_l]
  apply congrArg (avg G)
  funext x y
  exact sum_congr rfl fun a _ => by rw [h z x a y]

/-- Averaging the right effect given the left question preserves the joint mass (lem:expose). -/
lemma joint_eraseR [Nonempty Y] (ht : G.total ≠ 0) (h : LeftAt i M)
    (N : Sample n X Y → Op κ) : joint G ψ M (eraseR G i N) = joint G ψ M N := by
  unfold joint
  rw [← resample G ht i, ← resample G ht i (fun z => pair ψ (M z) (N z))]
  apply congrArg (expect G)
  funext z
  rw [← reaverage_right G (fun x y => pair ψ (M (update z i (x,y))) (N (update z i (x,y))))]
  simp only [eraseR, update_self, update_idem, pair_mix_r]
  apply congrArg (avg G)
  funext x y
  exact sum_congr rfl fun b _ => by rw [h z x y b]

/-- One rejected cell of a fresh comparison, with effects indexed by its answers (lem:expose). -/
def miss (i : Fin n) (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ) :=
  expect G fun z => ∑ a, ∑ b, if G.V (z i).1 (z i).2 a b then 0 else pair ψ (e a z) (f b z)

/-- Erasing a different left coordinate preserves the chosen test loss (lem:expose). -/
lemma miss_eraseL [Nonempty X] (ht : G.total ≠ 0) (hne : j ≠ i)
    (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ) (h : ∀ b, RightAt j (f b)) :
    miss G ψ i (fun a => eraseL G j (e a)) f = miss G ψ i e f := by
  simp only [miss, expect_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  let N' := fun z : Sample n X Y => if G.V (z i).1 (z i).2 a b then 0 else f b z
  have hn : RightAt j N' := by
    intro z x x' y
    simp only [N', update_of_ne hne.symm, h b z x x' y]
  have he (M' : Sample n X Y → Op ι) :
      joint G ψ M' N' = expect G (fun z =>
        if G.V (z i).1 (z i).2 a b then 0 else pair ψ (M' z) (f b z)) := by
    unfold joint
    apply congrArg (expect G)
    funext z
    unfold N'
    split <;> simp [pair]
  rw [← he, ← he, joint_eraseL G ψ ht _ hn]

/-- Erasing a different right coordinate preserves the chosen test loss (lem:expose). -/
lemma miss_eraseR [Nonempty Y] (ht : G.total ≠ 0) (hne : j ≠ i)
    (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ) (h : ∀ a, LeftAt j (e a)) :
    miss G ψ i e (fun b => eraseR G j (f b)) = miss G ψ i e f := by
  simp only [miss, expect_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  let M' := fun z : Sample n X Y => if G.V (z i).1 (z i).2 a b then 0 else e a z
  have hm : LeftAt j M' := by
    intro z x y y'
    simp only [M', update_of_ne hne.symm, h a z x y y']
  have he (N' : Sample n X Y → Op κ) :
      joint G ψ M' N' = expect G (fun z =>
        if G.V (z i).1 (z i).2 a b then 0 else pair ψ (e a z) (N' z)) := by
    unfold joint
    apply congrArg (expect G)
    funext z
    unfold M'
    split <;> simp [pair]
  rw [← he, ← he, joint_eraseR G ψ ht hm]

#print axioms joint_eraseL
#print axioms miss_eraseR
end MIPStar.GapFormal
