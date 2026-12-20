import Connes.GapFormal.FactorsErase

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Use the gap of this coordinate alone. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
variable {ι κ D : Type} {i j : Fin n}
open scoped MatrixOrder
/-- Vary only the left question of a single coordinate (lem:expose). -/
def row (i : Fin n) (m : Sample X Y → D) (z : Sample X Y) (x : X i) :=
  m (update z i (x,(z i).2))

/-- Vary only the right question of a single coordinate (lem:expose). -/
def col (i : Fin n) (m : Sample X Y → D) (z : Sample X Y) (y : Y i) :=
  m (update z i ((z i).1,y))

/-- The left slice ignores a simultaneous right update (lem:expose). -/
lemma LeftAt.row_eq {m : Sample X Y → D} (h : LeftAt i m) (z : Sample X Y) (x : X i) (y : Y i) :
    m (update z i (x,y)) = row i m z x := h z x y _

/-- The right slice ignores a simultaneous left update (lem:expose). -/
lemma RightAt.col_eq {m : Sample X Y → D} (h : RightAt i m) (z : Sample X Y) (x : X i) (y : Y i) :
    m (update z i (x,y)) = col i m z y := h z x _ y

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]
  [∀ i, Fintype (B i)] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {G : ∀ i, Game (X i) (Y i) (A i) (B i)} (ψ : ι × κ → ℂ)
  {M : Sample X Y → Op ι} {N : Sample X Y → Op κ}

/-- Difference of the two signed entropies in lem:expose at one summary label. -/
def potential (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (ψ : ι × κ → ℂ)
    (M : Sample X Y → Op ι) (N : Sample X Y → Op κ) :=
  joint G ψ (fun z => entropy (M z)) N - joint G ψ M (fun z => entropy (N z))

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
/-- Taking operator entropy preserves left dependence (lem:expose). -/
lemma LeftAt.ent {M : Sample X Y → Op ι} (h : LeftAt i M) :
    LeftAt i (fun z => entropy (M z)) := fun z x y y' => congrArg entropy (h z x y y')

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
/-- Taking operator entropy preserves right dependence (lem:expose). -/
lemma RightAt.ent {N : Sample X Y → Op κ} (h : RightAt i N) :
    RightAt i (fun z => entropy (N z)) := fun z x x' y => congrArg entropy (h z x x' y)

variable [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]

/-- The averaged local costs equal the difference of the two erasure potentials (lem:expose). -/
lemma potential_step (ht : ∀ i, (G i).total ≠ 0) (hL : LeftAt i M) (hR : RightAt i N) :
    expect G (fun z => leftCost (G i) ψ (row i M z) (col i N z) +
      rightCost (G i) ψ (row i M z) (col i N z)) =
    potential G ψ M (eraseR G i N) - potential G ψ (eraseL G i M) N := by
  unfold potential
  rw [joint_eraseR G ψ ht hL.ent, joint_eraseL G ψ ht _ hR.ent]
  have h (m : Sample X Y → Op ι) (k : Sample X Y → Op κ) :
      joint G ψ m k =
        expect G (fun z => avg (G i) (fun x y => pair ψ (m (update z i (x,y)))
          (k (update z i (x,y))))) := (resample G ht i _).symm
  simp only [h, eraseL, eraseR, update_self, update_idem]
  simp only [hL.row_eq, hR.col_eq,
    leftCost, rightCost, expect_add, expect_sub]
  ring

omit [DecidableEq ι] [DecidableEq κ] [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] in
/-- Resampling a coordinate preserves the joint expectation of the two slices (lem:expose). -/
lemma joint_rows (ht : ∀ i, (G i).total ≠ 0) (hL : LeftAt i M) (hR : RightAt i N) :
    expect G (fun z => avg (G i) (fun x y => pair ψ (row i M z x) (col i N z y))) =
      joint G ψ M N := by
  simpa only [hL.row_eq, hR.col_eq, joint] using
    resample G ht i (fun z => pair ψ (M z) (N z))

omit [DecidableEq ι] [DecidableEq κ] [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] in
/-- Averaging the fresh loss of the slices gives the loss on that coordinate (lem:expose). -/
lemma miss_rows (ht : ∀ i, (G i).total ≠ 0) (e : A i → Sample X Y → Op ι)
    (f : B i → Sample X Y → Op κ)
    (he : ∀ a, LeftAt i (e a)) (hf : ∀ b, RightAt i (f b)) :
    expect G (fun z => fresh (G i) ψ (fun x a => row i (e a) z x) (fun y b => col i (f b) z y)) =
      miss G ψ i e f := by
  unfold miss
  rw [← resample G ht i (fun z => ∑ a, ∑ b, if (G i).V (z i).1 (z i).2 a b then 0
    else pair ψ (e a z) (f b z))]
  simp only [fresh, update_self, (he _).row_eq, (hf _).col_eq]

variable [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]

/-- One tested summary and one untested coordinate. No conditioning on success occurs
(lem:expose). -/
theorem transition {ρ δ a : ℝ} (ht : ∀ i, (G i).total ≠ 0)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (hL : LeftAt i M) (hR : RightAt i N)
    (e : A i → Sample X Y → Op ι) (f : B i → Sample X Y → Op κ)
    (he : ∀ a, LeftAt i (e a)) (hf : ∀ b, RightAt i (f b))
    (ep : ∀ a z, 0 ≤ e a z) (fp : ∀ b z, 0 ≤ f b z)
    (et : ∀ z, ∑ a, e a z = M z) (ft : ∀ z, ∑ b, f b z = N z) :
    (1-ρ) * (a*(1-a)*δ * joint G ψ M N - (1-a)*miss G ψ i e f) ≤
      a * (potential G ψ M (eraseR G i N) - potential G ψ (eraseL G i M) N) := by
  have step := expect_mono G fun z : Sample X Y =>
    branch_bound (ht i) (hq i) hd (mc i) hr hu ha hb ψ (row i M z) (col i N z)
      (fun x a => row i (e a) z x) (fun y b => col i (f b) z y)
      (fun _ _ => ep _ _) (fun _ _ => fp _ _) (fun _ => et _) (fun _ => ft _)
  rw [expect_scale, expect_sub, expect_scale, expect_scale, expect_scale,
    potential_step ψ ht hL hR, joint_rows ψ ht hL hR, miss_rows ψ ht e f he hf] at step
  exact step

#print axioms transition

end MIPStar.GapFormal.Independent
