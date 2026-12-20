import Connes.GapFormal.Layered
import Connes.GapFormal.ShiftPair

/-! Dinur/paper/costexpose.tex, lem:exposed. A one-trial inequality on two
arbitrary refined effects suffices for every exposed comparison in every power. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur.Bridge Connes.Dinur.Transfer
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B}
  {r : Rates} {a : Price} {w : X → Y → ℝ}

/-- Branch input to the tensorization. No normalization of a branch or its individual effects is
needed. The price is fixed before exposing the subset (lem:exposed). -/
def LocalCost (G : Game X Y A B) (r : Rates) (a : Price) (w : X → Y → ℝ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ψ : ι × κ → ℂ) (M : X → Op ι) (N : Y → Op κ) (e : X → A → Op ι) (f : Y → B → Op κ),
    (∀ x i, 0 ≤ e x i) → (∀ y j, 0 ≤ f y j) →
    (∀ x, ∑ i, e x i = M x) → (∀ y, ∑ j, f y j = N y) →
    Dues r a (fresh G ψ e f) (leftCost G ψ M N + rightCost G ψ M N)
      (avg G (fun x y => w x y * pair ψ (M x) (N y)))

omit [Nonempty X] [Nonempty Y] in
/-- Average the branch allocations over the original product law (lem:exposed). -/
lemma Dues.averaged {l d p : Sample n X Y → ℝ} (G : Game X Y A B)
    (h : ∀ z, Dues r a (l z) (d z) (p z)) :
    Dues r a (expect G l) (expect G d) (expect G p) :=
  Dues.sum _ fun z _ => (h z).scale (prod_nonneg fun _ _ => G.μ_nonneg ..)

/-- One adjacent pair of flags. The local branch estimates hold for unnormalized matching effects
and are averaged over the original law (lem:exposed). -/
theorem LocalCost.transition (hw : LocalCost G r a w) (ht : G.total ≠ 0)
    (ψ : ι × κ → ℂ) {i : Fin n} {M : Sample n X Y → Op ι} {N : Sample n X Y → Op κ}
    (hL : LeftAt i M) (hR : RightAt i N)
    (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ)
    (he : ∀ u, LeftAt i (e u)) (hf : ∀ v, RightAt i (f v))
    (ep : ∀ u z, 0 ≤ e u z) (fp : ∀ v z, 0 ≤ f v z)
    (et : ∀ z, ∑ u, e u z = M z) (ft : ∀ z, ∑ v, f v z = N z) :
    Dues r a (miss G ψ i e f)
      (potential G ψ M (eraseR G i N) - potential G ψ (eraseL G i M) N)
      (shifted G ψ w i M N) := by
  rw [← miss_rows ψ ht e f he hf, ← potential_step ψ ht hL hR,
    ← shifted_rows G ψ w ht hL hR]
  apply Dues.averaged
  intro z
  exact hw ι κ ψ (row i M z) (col i N z)
    (fun x u => row i (e u) z x) (fun y v => col i (f v) z y)
    (fun _ _ => ep _ _) (fun _ _ => fp _ _) (fun _ => et _) (fun _ => ft _)

#print axioms LocalCost.transition
end MIPStar.GapFormal.Signal
