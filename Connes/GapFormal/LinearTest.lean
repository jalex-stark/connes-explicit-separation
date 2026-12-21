import Connes.GapFormal.ShiftPair

/-! Dinur/paper/costrest.tex eq:inspect. Allow a real linear functional
of the local answer statistics. This includes both the mass under the
changed density and the charge only on active comparisons. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (k : X → Y → A → B → ℝ) (ψ : ι × κ → ℂ)

/-- A linear functional on a branch with operator-valued refinements (eq:inspect). -/
def value (e : X → A → Op ι) (f : Y → B → Op κ) :=
  avg G fun x y => ∑ u, ∑ v, k x y u v * pair ψ (e x u) (f y v)

/-- The corresponding quantity at coordinate i of a whole word (eq:inspect). -/
def valueAt (i : Fin n) (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ) :=
  ∑ u, ∑ v, shifted G ψ (fun x y => k x y u v) i (e u) (f v)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Rewrite the fresh linear statistic as an expectation over the full question string
(eq:inspect). -/
lemma valueAt_eq (i : Fin n) (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ) :
    valueAt G k ψ i e f =
      expect (copies n G) (fun z => ∑ u, ∑ v, k (z i).1 (z i).2 u v * pair ψ (e u z) (f v z)) := by
  simp only [valueAt,shifted,expect_sum]

variable [Nonempty X] [Nonempty Y]

/-- One-trial analytic requirement before any exposure of the other slots (eq:inspect). -/
def UnitCost (t : ℝ) : Prop :=
  ∀ (U V : Type) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (φ : U × V → ℂ) (M : X → Op U) (N : Y → Op V)
    (e : X → A → Op U) (f : Y → B → Op V),
    (∀ x u, 0 ≤ e x u) → (∀ y v, 0 ≤ f y v) →
    (∀ x, ∑ u, e x u = M x) → (∀ y, ∑ v, f y v = N y) →
    value G k φ e f ≤ t * (leftCost G φ M N + rightCost G φ M N)

variable {G k} {t : ℝ} {i : Fin n}

/-- Control one linear test by the corresponding change of entropy potential (eq:inspect). -/
theorem UnitCost.transition (h : UnitCost G k t) (ht : G.total ≠ 0)
    {M : Sample n X Y → Op ι} {N : Sample n X Y → Op κ}
    (hL : LeftAt i M) (hR : RightAt i N)
    (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ)
    (he : ∀ u, LeftAt i (e u)) (hf : ∀ v, RightAt i (f v))
    (ep : ∀ u z, 0 ≤ e u z) (fp : ∀ v z, 0 ≤ f v z)
    (et : ∀ z, ∑ u, e u z = M z) (ft : ∀ z, ∑ v, f v z = N z) :
    valueAt G k ψ i e f ≤ t *
      (potential (copies n G) ψ M (eraseR (copies n G) i N) - potential (copies n G) ψ (eraseL (copies n G) i M) N) := by
  rw [← potential_step ψ (fun _ => ht) hL hR,← expect_scale,valueAt_eq,← resample (copies n G) (fun _ => ht) i
    (fun z => ∑ u, ∑ v, k (z i).1 (z i).2 u v * pair ψ (e u z) (f v z))]
  simp only [Function.update_self,(he _).row_eq,(hf _).col_eq]
  exact expect_mono _ fun z =>
    h ι κ ψ (row i M z) (col i N z)
      (fun x u => row i (e u) z x) (fun y v => col i (f v) z y)
      (fun _ _ => ep _ _) (fun _ _ => fp _ _) (fun _ => et _) (fun _ => ft _)

end MIPStar.GapFormal.ScalePrice
