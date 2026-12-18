import Connes.MatrixSupport.Clamp
import Connes.MatrixSupport.Trace
import Connes.CapPrice.Scale
import Connes.CapPrice.Clamp

/-!
# One high mode per selected rectangle

Normalize by the larger endpoint mass and the capped fraction. The rectangular fourth-moment
estimate gives a scale-free pairing with the singular-value clamp.
Each rectangle keeps its own defect instead of a common lower cutoff.
-/
namespace MIPStar.Connes.CapPrice
open MIPStar.Connes.MatrixSupport

open OneMatch (Edge clipped_energy)
open Matrix AltPort Crown Finset
open Terminal (Window)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ}

structure Sample (W : Fin h → UnitaryMatrix m) (n : ℕ) (δ : ℝ) (A B V : CMatrix m) : Prop where
  positive : 0 < δ
  bound : δ ≤ 1/2
  left : A * V = V
  right : V * B = V
  law : V - heat W n V = δ • V
  mass : δ * hsNorm V^2 = cap δ * max (normalizedTrace A).re (normalizedTrace B).re
  pair : 5/6*hsNorm V^2 ≤ (metric m).dot V (matrixRectClamp V)
  energy : (n:ℝ) * matrixCoordinateEnergy W (matrixRectClamp V) ≤ 4*(δ*hsNorm V^2)

theorem Sample.small (s : Sample W n δ A B V) :
    hsNorm (δ • V)^2 ≤ (δ*hsNorm V^2)/2 := by
  rw [hs_scale,abs_of_pos s.positive,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left s.bound s.positive.le) (sq_nonneg (hsNorm V))]

theorem Sample.weighted (s : Sample W n δ A B V) :
    5/6*(δ*hsNorm V^2) ≤ (metric m).dot (δ • V) (matrixRectClamp V) := by
  rw [Form.scale,mul_left_comm]
  exact mul_le_mul_of_nonneg_left s.pair s.positive.le

variable [NeZero m] [NeZero h]

theorem sample (P : MatrixScalarGapPartition W g) (hne : ∀ i, P.E i ≠ 0)
    (hσ : matrixScalarMixingError P.E (heat W n) ≤ 1/64) {i j : Fin P.n}
    (he : Edge W n (P.E i) (P.E j) δ) :
    ∃ V, Sample W n δ (P.E i) (P.E j) V := by
  obtain ⟨lam,rfl,ha,hb,Y,hy,hl,hr,he'⟩ := he
  let M := max (normalizedTrace (P.E i)).re (normalizedTrace (P.E j)).re
  have hm : 0 < M :=
    (matrixProjection_trace_re_pos (P.projection i) (hne i)).trans_le (le_max_left _ _)
  obtain ⟨V,hv,hvl,hvr,hvm,hve⟩ := exists_matrixRectangle_rescaled_eigenvector
    (heat W n) _ _ Y hy hl hr lam M hm he'
  let F := matrixMarkovPowerCP W n
  let σ := matrixScalarMixingError P.E (heat W n)
  have hc (k : Fin P.n) (Z : CMatrix m) (hL : P.E k * Z = Z) (hR : Z * P.E k = Z) :
      hsNorm (F Z - (normalizedTrace Z / normalizedTrace (P.E k)) • P.E k) ≤ σ * hsNorm Z :=
    matrixScalarMixingError_hsNorm_le _ _ k Z hL hR
  have hmt := (matrixUCP_rectangular_moment_bounds F (matrixLazyMarkov_pow_one W n)
    _ _ (P.projection i) (P.projection j) (hne i) (hne j) lam σ (hc i) (hc j)
    V hv hvl hvr hvm hve).1
  have hs : σ ≤ 1/64 := hσ
  let Z := factor (1-lam) • V
  have hk := fourth ha hb hs (show (lam^2 - σ)*hsNorm (star V * V)^2 ≤ hsNorm V^2 by
    rw [hvm]; exact hmt)
  rw [Complex.coe_smul] at hve
  have heZ : heat W n Z = lam • Z := by
    unfold Z
    rw [Lines.heat_real,hve,smul_comm]
  have hp := sub_pos.mpr hb
  refine ⟨Z,hp,by linarith only [ha],?_,?_,?_,?_,?_,clipped_energy heZ ha⟩
  · unfold Z
    rw [Matrix.mul_smul,hvl]
  · unfold Z
    rw [Matrix.smul_mul,hvr]
  · rw [heZ,sub_smul,one_smul]
  · unfold Z
    rw [scale_mass hp,hvm]
  exact (show 5/6*hsNorm Z^2 ≤ (metric m).dot Z (matrixRectClamp Z) by
    change hsNorm (star Z * Z)^2 ≤ 9/8 * hsNorm Z^2 at hk
    linarith only [clamp_pair Z,hk])

omit [NeZero m] [NeZero h] in
theorem reverse_edge {A B : CMatrix m} (ha : IsStarProjection A) (hb : IsStarProjection B)
    (e : Edge W n A B δ) : Edge W n B A δ := by
  obtain ⟨b,rfl,hb₁,hb₂,X,hx,hl,hr,hv⟩ := e
  refine ⟨b,rfl,hb₁,hb₂,star X,star_ne_zero.mpr hx,?_,?_,?_⟩
  · simpa only [Matrix.star_mul,hb.isSelfAdjoint.star_eq] using congrArg star hr
  · simpa only [Matrix.star_mul,ha.isSelfAdjoint.star_eq] using congrArg star hl
  rw [Complex.coe_smul] at hv ⊢
  rw [matrixLazyMarkov_pow_star W n X,hv,star_smul,star_trivial]

end
end MIPStar.Connes.CapPrice
