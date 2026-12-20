import Connes.Dinur.BridgePath.Signs

/-! The state distance and the cost of an opposite parity comparison. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {A B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B]

def chord (v w : ι → ℂ) : ℝ := Real.sqrt (BridgeJoin.sq (v - w))

theorem chord_nn (v w : ι → ℂ) : 0 ≤ chord v w := Real.sqrt_nonneg _

theorem chord_sq (v w : ι → ℂ) : chord v w ^ 2 = BridgeJoin.sq (v - w) :=
  Real.sq_sqrt (sq_nonnegative _)

theorem chord_dist (v w : ι → ℂ) :
    chord v w = dist (WithLp.toLp 2 v : EuclideanSpace ℂ ι) (WithLp.toLp 2 w) := by
  rw [chord, sq_norm, Real.sqrt_sq (norm_nonneg _), WithLp.toLp_sub, dist_eq_norm]

theorem chord_symm (v w : ι → ℂ) : chord v w = chord w v := by
  rw [chord_dist, chord_dist, dist_comm]

theorem chord_triangle (v w z : ι → ℂ) : chord v z ≤ chord v w + chord w z := by
  simp only [chord_dist]
  exact dist_triangle _ _ _

variable [DecidableEq ι] [DecidableEq κ]

theorem chord_unit {U : Op ι} (hu : Uᴴ * U = 1) (v w : ι → ℂ) :
    chord (U *ᵥ v) (U *ᵥ w) = chord v w := by
  rw [chord, ← Matrix.mulVec_sub, BridgeJoin.sq, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, hu, one_mulVec]
  rfl

/-- The cost of multiplying a unitary prefix on its right by one more test. -/
theorem prepend_step {U : Op ι} (hu : Uᴴ * U = 1) (X : Op ι) (v z : ι → ℂ) :
    chord (U *ᵥ v) z ≤ chord v (X *ᵥ v) + chord ((U * X) *ᵥ v) z := by
  rw [← mulVec_mulVec, ← chord_unit hu v (X *ᵥ v)]
  exact chord_triangle _ _ _

theorem prepend_move {U : Op ι} (hu : Uᴴ * U = 1) (v w z : ι → ℂ) :
    chord (U *ᵥ v) z ≤ chord v w + chord (U *ᵥ w) z := by
  rw [← chord_unit hu v w]
  exact chord_triangle _ _ _

theorem reflection_cost {U : Op ι} (hstar : Uᴴ = U) (hu : Uᴴ * U = 1) (v : ι → ℂ) :
    chord v (U *ᵥ v) ^ 2 = 2 * (BridgeJoin.sq v - (star v ⬝ᵥ (U *ᵥ v)).re) := by
  have hh : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec]
  have hh' : star (U *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (U *ᵥ v) := by
    rw [star_mulVec, ← dotProduct_mulVec, hstar]
  simp only [chord_sq, BridgeJoin.sq, star_sub, sub_dotProduct, dotProduct_sub, hh, hh', Complex.sub_re]
  ring

/-- A single path step has exactly four times the sign disagreement mass as
its squared length. The underlying outcomes can include arbitrary refinements. -/
theorem sign_cost (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (f : A → Bool) (g : B → Bool) :
    chord v ((obs P f ⊗ₖ obs Q g) *ᵥ v) ^ 2 =
      4 * event v P Q (fun a b => f a ^^ g b) := by
  have hs : (obs P f ⊗ₖ obs Q g)ᴴ = obs P f ⊗ₖ obs Q g := by
    rw [conjTranspose_kronecker, obs_star, obs_star]
  rw [reflection_cost hs (kron_unit (obs_unit P f) (obs_unit Q g))]
  change 2 * (BridgeJoin.sq v - pair v (obs P f) (obs Q g)) = _
  rw [← pair_one v, ← P.sum, ← Q.sum]
  simp only [obs, event, pair_sum_l, pair_sum_r, pair_smul_l, pair_smul_r,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun b _ => ?_
  have scalar (p q : Bool) (x : ℝ) :
      2 * (x - sgn q * (sgn p * x)) = 4 * (if p ^^ q then x else 0) := by
    cases p <;> cases q <;> simp [sgn] <;> ring
  exact scalar (f a) (g b) _

#print axioms sign_cost
end MIPStar.Connes.Dinur.BridgePath
