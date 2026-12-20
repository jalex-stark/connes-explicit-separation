import Connes.GapFormal.ClosedScore
import Connes.Dinur.BridgeWalsh.Bilateral

/-! Dinur/paper/data.tex and bilateral.tex, lem:both.
The same answer carries a pair of strings and possibly several old answers.
A cell-specific local readout selects which old answer to test. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgeJoin BridgePath BridgeWalsh
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- The two reported strings represent characters in each local basis (lem:both). -/
abbrev Pair (m : ℕ) := Bits m × Bits m

/-- Use the mask as the first argument, so that the chord endpoints have exactly the same
orientation as in the Walsh lemmas (lem:both). -/
def charOf {m : ℕ} (s : Bits m) : Character (Bits m) :=
  ⟨fun u => (dot m).bit u s,(dot m).left s⟩

variable {m K : ℕ} {A B U V : Type} (l : A → Pair m) (r : B → Pair m)

/-- Entry order is a,b then c,d then g,h on the left. On the right the order is A,C then B,D then
E,F. The functions can ignore all refinements (lem:both). -/
def gridOf : BinaryGrid m K A B :=
  ⟨fun a => charOf (l a).1,fun a => charOf (l a).2,
    fun a => charOf (l a).1,fun a => charOf (l a).2,
    fun _ a => charOf (l a).1,fun _ a => charOf (l a).2,
    fun b => charOf (r b).1,fun b => charOf (r b).1,
    fun b => charOf (r b).2,fun b => charOf (r b).2,
    fun b => charOf (r b).1,fun b => charOf (r b).2⟩

variable [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {v : ℝ}

/-- Each of the four old tests uses a different pair of local readouts (lem:both). -/
structure DataChecks (G : Game (Bits m) (Bits m) U V) (l : A → Pair m) (r : B → Pair m)
    (e11 e12 e21 e22 : A → B → Bool) where
  f11 : A → U
  f12 : A → U
  f21 : A → U
  f22 : A → U
  g11 : B → V
  g12 : B → V
  g21 : B → V
  g22 : B → V
  h11 : e11 = fun a b => G.V (l a).2 (r b).2 (f11 a) (g11 b)
  h12 : e12 = fun a b => G.V (l a).1 (r b).2 (f12 a) (g12 b)
  h21 : e21 = fun a b => G.V (l a).2 (r b).1 (f21 a) (g21 b)
  h22 : e22 = fun a b => G.V (l a).1 (r b).1 (f22 a) (g22 b)

variable {e11 e12 e21 e22 : A → B → Bool}

/-- The bilateral old-value obstruction on the actual four data cells. Both paths use the full
strings of their respective masks (lem:both). -/
theorem four_events (G : Game (Bits m) (Bits m) U V) (hq : G.qValue ≤ v)
    (law : ∀ x y, G.μ x y = unif x * unif y) (hv : 0 ≤ v) (hu : v < 1)
    (D : DataChecks G l r e11 e12 e21 e22) (S : Board (Labels K) A B ι κ)
    (x : ι × κ → ℂ) (hx : BridgeJoin.sq x = 1) :
    Real.sqrt ((event x S.row1 S.col2 e12 + event x S.row2 S.col1 e21 +
      (event x S.row1 S.col1 e11 + event x S.row2 S.col2 e22)) / 4) ≤
    Real.sqrt v + Real.sqrt (1-v) * Real.sqrt
      ((S.cubeMean (gridOf l r) (dot m) x unif +
        S.swap.cubeMean (gridOf l r).swap (dot m) x unif)/4) := by
  let P : Cell (Bits m) A B ι κ := ⟨S.row1,S.col2,fun a => (l a).1,fun b => (r b).2⟩
  let R : Cell (Bits m) A B ι κ := ⟨S.row2,S.col1,fun a => (l a).2,fun b => (r b).1⟩
  let P' : Cell (Bits m) A B ι κ := ⟨S.row1,S.col1,fun a => (l a).2,fun b => (r b).2⟩
  let R' : Cell (Bits m) A B ι κ := ⟨S.row2,S.col2,fun a => (l a).1,fun b => (r b).1⟩
  have h := game_uniform (ι:=ι) (κ:=κ) G hq law (BridgeWalsh.Code.same _)
    (BridgeWalsh.Code.same _)
  have h₂ := P.bilateral R (dot m) (dot_symm m) (dot_inj m) hv
    (h.answers D.f12 D.g12) (h.answers D.f21 D.g21) P' R' (dot m) (dot_symm m)
    (dot_inj m) (h.answers D.f11 D.g11) (h.answers D.f22 D.g22) hu x
  rw [hx,Real.sqrt_one,mul_one,
    Cell.chord_cube _ _ _ S (gridOf l r) x rfl rfl rfl rfl (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl),
    Cell.chord_cube _ _ _ S.swap (gridOf l r).swap x rfl rfl rfl rfl (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)] at h₂
  simp only [D.h12,D.h21,D.h11,D.h22]
  exact h₂

#print axioms four_events
end MIPStar.GapFormal.Affine
