import Connes.GapFormal.PlaneSmall

/-! costdirections.tex. Nearest rows and their weighted correction costs. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}

open Signal (Draw)
open Grove.Decode SumTest
variable [Fintype F]
local notation "μ" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

/-- Require every row to represent a function of bounded degree (sec:directions). -/
def Fits (d : ℕ) (g : Grid F) := ∀ y, Degree d (fun x => g x y)

/-- Select a nearest bounded-degree row separately on each slice (sec:directions). -/
structure Nearest (d : ℕ) (f g : Grid F) : Prop where
  fits : Fits d g
  le : ∀ k, Fits d k → ∀ y, cost f g y ≤ cost f k y

variable {f g k : Grid F}

omit [Fintype F] in
/-- Represent a grid with bounded row degree by a family of polynomials (sec:directions). -/
lemma represent (h : Fits d g) : ∃ r, Bounds d r ∧ g = cells r := by
  unfold Fits Degree at h
  choose r hr e using h
  exact ⟨r,hr,funext fun x => funext fun y => (e y x).symm⟩

omit [Fintype F] in
/-- A bounded polynomial family gives a legal row grid (sec:directions). -/
lemma fits_cells {r : F → F[X]} (h : Bounds d r) : Fits d (cells r) :=
  fun y => ⟨r y,h y,fun _ => rfl⟩

/-- Slice-wise nearest choice minimizes total grid discrepancy (sec:directions). -/
lemma Nearest.mean (h : Nearest d f g) (t : Fits d k) : gap f g ≤ gap f k :=
  (μ).mono (h.le k t)

/-- Mean squared deviation of the row costs from a given center (sec:directions). -/
def dev (f g : Grid F) (e : ℝ) := (μ).E fun y => (cost f g y-e)^2

/-- The squared deviation of the mean is at most the mean squared deviation (sec:directions). -/
lemma dev_mean (f g : Grid F) (e : ℝ) : (gap f g-e)^2 ≤ dev f g e := by
  have i := sub_nonneg.mp (variance_pos (μ) (fun y => cost f g y-e))
  rw [Draw.sub,Draw.const] at i
  exact i

#print axioms represent
#print axioms dev_mean
end MIPStar.GapFormal.ScalePrice.Plane
