import Connes.GapFormal.PlaneAsymmetric

/-! costdirections.tex, eq:contract. Mean discrepancy on two oriented slices. -/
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

/-- Field-valued table indexed by two field coordinates (eq:contract). -/
abbrev Grid (F : Type) := F → F → F
/-- Exchange the two grid coordinates (eq:contract). -/
def rev {X : Type} (f : F → F → X) := fun x y => f y x
/-- Evaluate each polynomial along its row (eq:contract). -/
def cells (r : F → F[X]) : Grid F := fun x y => (r y).eval x

omit [Fintype F] [Field F] in
/-- Reversing the coordinates twice recovers the grid (eq:contract). -/
lemma twice {X : Type} (f : F → F → X) : rev (rev f) = f := rfl

/-- Mean discrepancy on one row (eq:contract). -/
def cost (f g : Grid F) (y : F) := (μ).E fun x => Grove.Decode.miss (f x y) (g x y)
/-- Overall discrepancy between two grids (eq:contract). -/
def gap (f g : Grid F) := (μ).E (cost f g)
/-- Indicator that the two row polynomials differ (eq:contract). -/
def cuts (r s : F → F[X]) (y : F) := Grove.Decode.miss (r y) (s y)
/-- Fraction of rows with different polynomial answers (eq:contract). -/
def rate (r s : F → F[X]) := (μ).E (cuts r s)


variable (f g k : Grid F)
/-- Row discrepancy is nonnegative (eq:contract). -/
lemma cost_nn (y : F) : 0 ≤ cost f g y := (μ).nn fun _ => miss_nn _ _
/-- Grid discrepancy is nonnegative (eq:contract). -/
lemma gap_nn : 0 ≤ gap f g := (μ).nn (cost_nn f g)
/-- Grid discrepancy is at most one (eq:contract). -/
lemma gap_cap : gap f g ≤ 1 := by
  refine ((μ).mono ?_).trans ((μ).const 1).le
  intro y
  exact ((μ).mono fun x => miss_cap (f x y) (g x y)).trans ((μ).const 1).le

/-- Exchanging the grids preserves each row cost (eq:contract). -/
lemma cost_symm : cost f g = cost g f :=
  funext fun _ => (μ).cong fun _ => miss_swap _ _

/-- Row costs obey the triangle inequality (eq:contract). -/
lemma cost_tri (y : F) : cost f k y ≤ cost f g y + cost g k y := by
  unfold cost
  rw [← Draw.add]
  exact (μ).mono fun _ => miss_tri _ _ _

/-- Exchanging the grids preserves their discrepancy (eq:contract). -/
lemma gap_symm : gap f g = gap g f := by rw [gap,cost_symm]; rfl

/-- Reversing both grids preserves discrepancy (eq:contract). -/
lemma gap_rev : gap (rev f) (rev g) = gap f g :=
  (μ).flip (μ) (fun x y => Grove.Decode.miss (f x y) (g x y))

/-- Grid discrepancy satisfies the triangle inequality (eq:contract). -/
lemma gap_tri : gap f k ≤ gap f g + gap g k := by
  unfold gap
  rw [← Draw.add]
  exact (μ).mono (cost_tri f g k)

#print axioms gap_tri
end MIPStar.GapFormal.ScalePrice.Plane
