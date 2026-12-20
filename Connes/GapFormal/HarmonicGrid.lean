import Connes.GapFormal.HarmonicFeature

/-! costblock.tex, eq:embedded. Exact finite Gram representation for all spectra in a block test. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage


namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Real
variable {x y c : ℝ}

open MeasureTheory

/-- The feature integral also handles zero coordinates (eq:embedded). -/
lemma pair_integral (p : 0 < c) (a : Safe c x) (b : Safe c y) :
    (∫ s in (0:ℝ)..1, feature c x s * feature c y s) = coeff x y := by
  rcases a with e|e
  · simp [e,feature,coeff]
  rcases b with d|d
  · simp [d,feature,coeff]
  exact model p e d

variable {I : Type}

/-- Choose one scale that makes every spectral coordinate safe (eq:embedded). -/
theorem common_scale [Fintype I] (s : I → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, Safe c (s i) := by
  let c := ∑ i, ((s i)^2)⁻¹
  have h (i : I) : 0 ≤ ((s i)^2)⁻¹ := by positivity
  have p : 0 ≤ c := sum_nonneg (fun i _ => h i)
  refine ⟨1+c,by positivity,fun i => ?_⟩
  by_cases e : s i = 0
  · exact Or.inl e
  have f : ((s i)^2)⁻¹ ≤ c := single_le_sum (f := fun j => ((s j)^2)⁻¹)
    (fun j _ => h j) (mem_univ i)
  right
  calc
    1 = ((s i)^2)⁻¹ * (s i)^2 := (inv_mul_cancel₀ (pow_ne_zero _ e)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Finite quadrature rule with a scale for the feature representation (eq:embedded). -/
structure Scheme extends Grid where
  scale : ℝ

/-- Require the rule to reproduce each pairwise overlap coefficient (eq:embedded). -/
def Exact (Q : Scheme) (s : I → ℝ) : Prop :=
  ∀ i j, Q.avg (fun u => feature Q.scale (s i) u * feature Q.scale (s j) u) =
    coeff (s i) (s j)

/-- Construct a common exact finite representation of all pairwise overlaps (eq:embedded). -/
theorem exact_scheme [Fintype I] (s : I → ℝ) : ∃ Q : Scheme, Exact Q s := by
  obtain ⟨c,p,a⟩ := common_scale s
  let f (u : ℝ) (ij : I × I) := feature c (s ij.1) u * feature c (s ij.2) u
  have d : Continuous f := continuous_pi fun ij =>
    (feature_cont (a ij.1)).mul (feature_cont (a ij.2))
  obtain ⟨n,w,z,r,l,m⟩ := finite_integral _ d.continuousOn
  refine ⟨⟨⟨n,z,w,l,r⟩,c⟩,fun i j => ?_⟩
  exact (m (i,j)).trans (pair_integral p (a i) (a j))

#print axioms exact_scheme
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
