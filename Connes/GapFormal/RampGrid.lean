import Connes.GapFormal.RampBounds

/-! costscaleprice.tex, sec:scaleprice. Exact simultaneous integration at finitely many
eigenvalues, in coordinates s=((1-u)/u)^5. The weights include the Jacobian. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}
open Bill Connes.Dinur.BridgeLift
variable {I : Type}

/-- Nonnegative fifth root used for the bounded parametrization (sec:scaleprice). -/
def root (x : ℝ) := x ^ (((5:ℕ):ℝ)⁻¹)
/-- Clipped power at the fifth root of an eigenvalue (sec:scaleprice). -/
def cut (x u : ℝ) := wave (root x) u

/-- The chosen fifth root is nonnegative (sec:scaleprice). -/
lemma root_pos (h : 0 ≤ x) : 0 ≤ root x := Real.rpow_nonneg h _

/-- Taking its fifth power recovers the eigenvalue (sec:scaleprice). -/
lemma fifth (h : 0 ≤ x) : root x ^ 5 = x :=
  Real.rpow_inv_natCast_pow h (by decide)

/-- Its tenth power gives the squared eigenvalue (sec:scaleprice). -/
lemma tenth (h : 0 ≤ x) : root x ^ 10 = x^2 := by
  rw [show 10 = 5*2 by decide,pow_mul,fifth h]

/-- One quadrature rule for a complete signed cost and all scalar moments (sec:scaleprice). -/
structure Grid where
  n : ℕ
  node : Fin n → ℝ
  w : Fin n → ℝ
  inside : ∀ j, node j ∈ Icc (0:ℝ) 1
  pos : ∀ j, 0 ≤ w j

/-- Evaluate a scalar function with the finite quadrature rule (sec:scaleprice). -/
def Grid.avg (Q : Grid) (f : ℝ → ℝ) := ∑ j, Q.w j * f (Q.node j)

/-- Moment requirements for one common rule on the entire spectrum (sec:scaleprice). -/
structure Fits (Q : Grid) (s : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ s i
  mass : ∀ i, Q.avg (cut (s i)) = 37/32 * (s i)^2
  joint : ∀ i j, Q.avg (fun u => cut (s i) u * cut (s j) u) =
    mixed (root (s i)) (root (s j))

/-- Bundle the required moments and the signed cost in a finite vector (sec:scaleprice). -/
def family (s : I → ℝ) (φ : ℝ → ℝ) (u : ℝ) : I ⊕ I × I ⊕ Unit → ℝ
  | .inl i => volumeWeight u * cut (s i) u
  | .inr (.inl (i,j)) => volumeWeight u * (cut (s i) u * cut (s j) u)
  | .inr (.inr _) => volumeWeight u * φ u

/-- The weighted family of moments and signed cost is continuous (sec:scaleprice). -/
lemma family_cont (s : I → ℝ) (φ : ℝ → ℝ) (h : ∀ i, 0 ≤ s i)
    (c : Continuous (fun u => volumeWeight u * φ u)) : Continuous (family s φ) := by
  apply continuous_pi
  rintro (i|⟨i,j⟩|_)
  · exact continuous_w (root_pos (h i))
  · exact continuous_pair (root_pos (h i)) (root_pos (h j))
  · exact c

#print axioms family_cont
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
