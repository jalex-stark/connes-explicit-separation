import Connes.Dinur.BridgeWalsh.Cell

/-!
# Twisted endpoint average and its Walsh blocks

The operator `P.cross R H` maps the R endpoint toward the P endpoint. It is
the adjoint of T in the paper. Averaging unitaries proves contraction directly.
Compressing between outcome projections gives the individual Walsh entries.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeWalsh
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin MIPStar.Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {A B U ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype U] [AddCommGroup U]

namespace Cell
variable (P R : Cell U A B ι κ) (H : Twist U)

def cross : Op (ι × κ) :=
  ∑ w, unif w • ∑ u, unif u • (sgn (H.bit u w) • (P.rot H u w * R.rot H w u))

lemma cross_gram : gram (P.cross R H) ≤ 1 := by
  refine gram_mean_le_one unif unif_nn (unif_total U) _ fun w => ?_
  refine gram_mean_le_one unif unif_nn (unif_total U) _ fun u => ?_
  have hu := unit_mul (P.rot_unit H u w) (R.rot_unit H w u)
  rw [gram, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, hu, smul_smul]
  cases H.bit u w <;> simp [sgn]

lemma cross_small : Small (P.cross R H) 1 :=
  small_gram (by rw [one_smul]; exact P.cross_gram R H)

variable (hsym : ∀ u w, H.bit u w = H.bit w u)
include hsym in
theorem cross_star : (P.cross R H)ᴴ = R.cross P H := by
  simp only [cross, conjTranspose_sum, conjTranspose_smul, star_trivial, conjTranspose_mul,
    rot_star, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  rw [hsym u w, smul_comm (unif w) (unif u)]

omit [Fintype U] in
private lemma masked (a b : A × B) (u w : U) :
    P.outcomes.E a * (P.rot H u w * R.rot H w u) * R.outcomes.E b =
      ((sgn (H.bit u (P.s a.1)) * sgn (H.bit w (P.t a.2))) *
        (sgn (H.bit w (R.s b.1)) * sgn (H.bit u (R.t b.2)))) •
        (P.outcomes.E a * R.outcomes.E b) := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (P.outcomes.E a * _), P.apply_rot, R.rot_apply,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]

variable (hinj : Function.Injective H.bit)
include hsym hinj

theorem block_entry (a b : A × B) :
    P.outcomes.E a * P.cross R H * R.outcomes.E b =
      ((Fintype.card U : ℝ)⁻¹ * sgn (H.bit (P.s a.1) (P.t a.2)) *
        (sgn (H.bit (P.s a.1) (R.s b.1)) * sgn (H.bit (P.t a.2) (R.t b.2))) *
        sgn (H.bit (R.s b.1) (R.t b.2))) • (P.outcomes.E a * R.outcomes.E b) := by
  simp only [cross, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    masked, smul_smul, ← Finset.sum_smul, mul_assoc (unif _), scalar_walsh H hsym hinj]

/-- The rightmost phase acts on a fixed state, before either question arrives. -/
theorem block_row (a : A × B) :
    P.outcomes.E a * P.cross R H =
      ((Fintype.card U : ℝ)⁻¹ * sgn (H.bit (P.s a.1) (P.t a.2))) •
        (P.outcomes.E a * R.rot H (P.s a.1) (P.t a.2) * R.phase H) := by
  apply proj_ext R.outcomes
  intro b
  rw [P.block_entry R H hsym hinj, Matrix.smul_mul, Matrix.mul_assoc _ (R.phase H),
    R.phase_apply, Matrix.mul_smul, Matrix.mul_assoc, R.rot_apply, Matrix.mul_smul,
    smul_smul, smul_smul]
  congr 1
  ring

/-- Squared block norm with both actual PVM refinements retained. -/
theorem block_probability (a : A) (b : B) (x : ι × κ → ℂ) :
    pair (P.cross R H *ᵥ x) (P.row.E a) (P.col.E b) =
      unif (P.s a) * unif (P.t b) *
        pair (R.rot H (P.s a) (P.t b) *ᵥ (R.phase H *ᵥ x)) (P.row.E a) (P.col.E b) := by
  have eq (v : ι × κ → ℂ) :
      pair v (P.row.E a) (P.col.E b) = BridgeJoin.sq (P.outcomes.E (a,b) *ᵥ v) :=
    (proj_sq P.row P.col (a,b) v).symm
  rw [eq, eq, mulVec_mulVec, P.block_row R H hsym hinj, Matrix.smul_mulVec, sq_scale]
  simp only [mulVec_mulVec, unif]
  have hs (t : Bool) : (sgn t)^2 = 1 := by cases t <;> norm_num [sgn]
  rw [mul_pow, hs, mul_one, pow_two, Matrix.mul_assoc]

end Cell
#print axioms Cell.cross_small
#print axioms Cell.cross_star
#print axioms Cell.block_probability
end MIPStar.Connes.Dinur.BridgeWalsh
