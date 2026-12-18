module

public import Connes.HighClip.Functional
public import Connes.HighClip.Range

@[expose] public section
/-! The approximation and upper-rank estimates of LiftCut at the
higher cutoff. The new lower estimate comes from a saturated subspace. -/
namespace MIPStar.Connes.HighClip
open LiftCut (phase phase_pi radius radius_phase scale corner radius_nonneg radius_le
  radius_support radius_image phase_trace)
open Matrix ThomGame.Analysis Crown Terminal
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

section
variable {S A M P B : CMatrix m} {u : ℝ}

theorem escape (r : ℕ) (hs : IsStarProjection S) (ha : S*A=A)
    (he : rectHSNorm r (A-M) ≤ u) (hb : matrixOpNorm B ≤ 1) (hp : (16/15:ℝ) • (M*B) = P) :
    rectHSNorm r ((1-S)*P) ≤ 16/15*u := by
  have hzero : (1-S)*A = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,ha,sub_self]
  have hx : (1-S)*P = (16/15:ℝ) • (((1-S)*(M-A))*B) := by
    rw [←hp, mul_smul_comm,←Matrix.mul_assoc,Matrix.mul_sub,hzero,sub_zero]
  have hs' : Move.Small (1-S) := Move.small_pi (by
    rw [hs.one_sub.isSelfAdjoint.isHermitian.eq,hs.one_sub.isIdempotentElem.eq]
    exact hs.one_sub)
  rw [hx,scale,abs_of_pos (by norm_num : (0:ℝ)<16/15)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply ((Move.small_op hb).right r).trans
  apply (hs'.left r).trans
  rwa [rectHSNorm_sub_comm]

theorem upper (r : ℕ) (hs : IsStarProjection S) (hp : IsStarProjection P)
    (ht : matrixTraceReal r S ≤ 1) (he : rectHSNorm r ((1-S)*P) ≤ 16/15*u) :
    matrixTraceReal r P ≤ 1 + (16/15*u)^2 := by
  have h := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) he 2
  have l := matrixTraceReal_projection_mul_mono r hs hp.le_one
  rw [Matrix.mul_one,matrixTraceReal_mul_comm] at l
  rw [corner r hs hp] at h
  linarith only [h,l,ht]

end

variable {L : Matrix (Fin n) (Fin m) ℂ} {X : Matrix (Fin m) (Fin d) ℂ}
   {M P B : CMatrix n} {u e : ℝ}

theorem approximate (r : ℕ) (hi : Lᴴ*L = 1)
    (he : rectHSNorm r (radius L X - M) ≤ u) (hb : matrixOpNorm B ≤ 1)
    (hp : (16/15:ℝ) • (B*M) = P) :
    rectHSNorm r (P*phase L X - (16/15:ℝ) • (B*(L*X))) ≤ 16/15*u := by
  have hv := Move.small_pi (phase_pi hi X)
  have ht : P*phase L X - (16/15:ℝ) • (B*(L*X)) =
      (16/15:ℝ) • (B*((M-radius L X)*phase L X)) := by
    rw [←hp,Matrix.smul_mul,Matrix.sub_mul,radius_phase hi,Matrix.mul_sub,
      Matrix.mul_assoc B M,smul_sub]
  rw [ht,scale,abs_of_pos (by norm_num : (0:ℝ)<16/15)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply ((Move.small_op hb).left r).trans
  apply (hv.right r).trans
  rwa [rectHSNorm_sub_comm]

variable {p : Profile} {W : Fin h → UnitaryMatrix m} {U : Fin h → UnitaryMatrix d}
    (H : Recovered p d W)

attribute [local instance] Spare.Recovered.pos

theorem locate [NeZero d] {R : CMatrix d} (hR : IsStarProjection R)
    (hsat : matrixRectAbs X*R = R) (hx : Move.Small X) (hu : 0 < u)
    (he : rectHSNorm d (radius H.L X - Block.E H.D (radius H.L X)) ≤ u) :
    ∃ P ∈ H.D, IsStarProjection P ∧ matrixTraceReal d P ≤ 1 + (16/15*u)^2 ∧
      matrixTraceReal d R - matrixTraceReal d P ≤ 16*u ∧
      rectHSNorm d ((1-phase H.L X*(phase H.L X)ᴴ)*P) ≤ 16/15*u ∧
      rectHSNorm d ((1-H.L*H.Lᴴ)*P) ≤ 16/15*u ∧
      ∃ B ∈ H.D, matrixOpNorm B ≤ 1 ∧
        rectHSNorm d (P*phase H.L X - (16/15:ℝ) • (B*(H.L*X))) ≤ 16/15*u := by
  letI := H.pos
  let A := radius H.L X
  have hm : Block.E H.D A ≤ 1 := by
    have h := Block.E_pos H.D (sub_nonneg.mpr (radius_le H.small hx))
    rw [map_sub,Block.E_one] at h
    exact sub_nonneg.mp h
  obtain ⟨P,hp,hP,hl,B,hb,hB,h₁,h₂⟩ := functional H.D (Block.E_mem _ _)
    (Block.E_pos _ (radius_nonneg _ _)) hm
  have hs := matrixPartialIsometry_final_projection (phase_pi H.iso X)
  have ht := phase_trace H.iso X
  have hd := escape d hs (radius_support H.iso X) he hB h₂
  have hr := locate_rank H.iso hP hR hsat hu he hl
  have hi := matrixPartialIsometry_final_projection
    (show IsStarProjection (H.Lᴴ*H.L) by rw [H.iso]; exact .one _)
  exact ⟨P,hp,hP,upper d hs hP ht hd,hr,hd,escape d hi (radius_image H.iso X) he hB h₂,
    B,hb,hB,approximate d H.iso he hB h₁⟩

end
end MIPStar.Connes.HighClip
