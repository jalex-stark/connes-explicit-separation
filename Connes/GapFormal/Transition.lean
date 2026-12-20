import Connes.GapFormal.Erase

/-! Dinur/paper/power.tex, lem:expose. One step of the mixed flag telescope.
The two endpoints share all information except the exposed side at position i. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ D : Type} {i : Fin n}

/-- Vary only the left question at a fixed coordinate (lem:expose). -/
def row (i : Fin n) (m : Sample n X Y → D) (z : Sample n X Y) (x : X) :=
  m (update z i (x,(z i).2))

/-- Vary only the right question at a fixed coordinate (lem:expose). -/
def col (i : Fin n) (m : Sample n X Y → D) (z : Sample n X Y) (y : Y) :=
  m (update z i ((z i).1,y))

/-- Left dependence reduces a pair update to its row (lem:expose). -/
lemma LeftAt.row_eq {m : Sample n X Y → D} (h : LeftAt i m) (z : Sample n X Y) (x : X) (y : Y) :
    m (update z i (x,y)) = row i m z x := h z x y _

/-- Right dependence reduces a pair update to its column (lem:expose). -/
lemma RightAt.col_eq {m : Sample n X Y → D} (h : RightAt i m) (z : Sample n X Y) (x : X) (y : Y) :
    m (update z i (x,y)) = col i m z y := h z x _ y

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {G : Game X Y A B} (ψ : ι × κ → ℂ)
  {M : Sample n X Y → Op ι} {N : Sample n X Y → Op κ}

/-- Difference of the two signed entropies in lem:expose at one summary label. -/
def potential (G : Game X Y A B) (ψ : ι × κ → ℂ)
    (M : Sample n X Y → Op ι) (N : Sample n X Y → Op κ) :=
  joint G ψ (fun z => entropy (M z)) N - joint G ψ M (fun z => entropy (N z))

omit [Fintype X] [Fintype Y] in
/-- Applying entropy preserves left dependence (lem:expose). -/
lemma LeftAt.ent {M : Sample n X Y → Op ι} (h : LeftAt i M) :
    LeftAt i (fun z => entropy (M z)) := fun z x y y' => congrArg entropy (h z x y y')

omit [Fintype X] [Fintype Y] in
/-- Applying entropy preserves right dependence (lem:expose). -/
lemma RightAt.ent {N : Sample n X Y → Op κ} (h : RightAt i N) :
    RightAt i (fun z => entropy (N z)) := fun z x x' y => congrArg entropy (h z x x' y)

variable [Nonempty X] [Nonempty Y]

/-- One flag change pays both local costs from the potential difference (lem:expose). -/
lemma potential_step (ht : G.total ≠ 0) (hL : LeftAt i M) (hR : RightAt i N) :
    expect G (fun z => leftCost G ψ (row i M z) (col i N z) +
      rightCost G ψ (row i M z) (col i N z)) =
    potential G ψ M (eraseR G i N) - potential G ψ (eraseL G i M) N := by
  unfold potential
  rw [joint_eraseR G ψ ht hL.ent, joint_eraseL G ψ ht _ hR.ent]
  have h (m : Sample n X Y → Op ι) (k : Sample n X Y → Op κ) :
      joint G ψ m k =
        expect G (fun z => avg G (fun x y => pair ψ (m (update z i (x,y)))
          (k (update z i (x,y))))) := (resample G ht i _).symm
  simp only [h, eraseL, eraseR, update_self, update_idem]
  simp only [hL.row_eq, hR.col_eq,
    leftCost, rightCost, expect_add, expect_sub]
  ring

omit [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y] in
/-- Average the row and column pairing to recover the original joint mass (lem:expose). -/
lemma joint_rows (ht : G.total ≠ 0) (hL : LeftAt i M) (hR : RightAt i N) :
    expect G (fun z => avg G (fun x y => pair ψ (row i M z x) (col i N z y))) = joint G ψ M N := by
  simpa only [hL.row_eq, hR.col_eq, joint] using
    resample G ht i (fun z => pair ψ (M z) (N z))

omit [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y] in
/-- Average the fresh loss at one coordinate to recover its full sample loss (lem:expose). -/
lemma miss_rows (ht : G.total ≠ 0) (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ)
    (he : ∀ a, LeftAt i (e a)) (hf : ∀ b, RightAt i (f b)) :
    expect G (fun z => fresh G ψ (fun x a => row i (e a) z x) (fun y b => col i (f b) z y)) =
      miss G ψ i e f := by
  unfold miss
  rw [← resample G ht i (fun z => ∑ a, ∑ b, if G.V (z i).1 (z i).2 a b then 0
    else pair ψ (e a z) (f b z))]
  simp only [fresh, update_self, (he _).row_eq, (hf _).col_eq]

variable [Nonempty A] [Nonempty B]

/-- One tested summary and one untested coordinate. No conditioning on success occurs
(lem:expose). -/
theorem transition {ρ δ a : ℝ} (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (hL : LeftAt i M) (hR : RightAt i N)
    (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ)
    (he : ∀ a, LeftAt i (e a)) (hf : ∀ b, RightAt i (f b))
    (ep : ∀ a z, 0 ≤ e a z) (fp : ∀ b z, 0 ≤ f b z)
    (et : ∀ z, ∑ a, e a z = M z) (ft : ∀ z, ∑ b, f b z = N z) :
    (1-ρ) * (a*(1-a)*δ * joint G ψ M N - (1-a)*miss G ψ i e f) ≤
      a * (potential G ψ M (eraseR G i N) - potential G ψ (eraseL G i M) N) := by
  have step := expect_mono G fun z : Sample n X Y =>
    branch_bound ht hq hd mc hr hu ha hb ψ (row i M z) (col i N z)
      (fun x a => row i (e a) z x) (fun y b => col i (f b) z y)
      (fun _ _ => ep _ _) (fun _ _ => fp _ _) (fun _ => et _) (fun _ => ft _)
  rw [expect_scale, expect_sub, expect_scale, expect_scale, expect_scale,
    potential_step ψ ht hL hR, joint_rows ψ ht hL hR, miss_rows ψ ht e f he hf] at step
  exact step

#print axioms transition
end MIPStar.GapFormal
