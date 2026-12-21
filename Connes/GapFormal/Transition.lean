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

end MIPStar.GapFormal
