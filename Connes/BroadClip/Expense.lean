module

public import Connes.BroadClip.Variance

@[expose] public section
/-!
# Trace charge for pressing a contraction

The positive-part trace lost to T X T is at most a small multiple of
the mass and an inverse multiple of the quadratic leakage.
-/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d : ℕ} {X T R : CMatrix d} {v : ℝ}

theorem estimate (ht : 0 ≤ T) (hx : 0 ≤ X) (v : ℝ) :
    v • (X - T*X*T) ≤
      (v+1) • ((1-T)*X*(1-T)) + (v^2) • (T*X*T) := by
  have h := star_left_conjugate_nonneg hx (1-T-v • T)
  rw [star_sub,star_sub,star_one,star_smul,star_trivial v,ht.isSelfAdjoint.star_eq] at h
  rw [←sub_nonneg]
  convert h using 1
  simp only [mul_sub,sub_mul,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_sub]
  module

theorem charge (ht : 0 ≤ T) (hu : T ≤ 1) (hx : 0 ≤ X) (hr : 1-T*T ≤ R*R)
    (hv : 0 < v) :
    (normalizedTrace (X-T*X*T)⁺).re ≤ v*(normalizedTrace X).re + ((v+1)/v)*leak R X := by
  have ht' := ht.isSelfAdjoint
  have h₁ := star_left_conjugate_nonneg hx T
  have h₂ := star_left_conjugate_nonneg hx (1-T)
  rw [ht'.star_eq] at h₁
  rw [star_sub,star_one,ht'.star_eq] at h₂
  obtain ⟨Q,hq,he,_⟩ := normalizedTrace_posPart_variational
    (hx.isSelfAdjoint.sub h₁.isSelfAdjoint)
  have hb := normalizedTrace_mul_re_mono hq.nonneg (estimate ht hx v)
  rw [normalizedTrace_mul_comm Q,normalizedTrace_mul_comm Q,smul_mul_assoc,add_mul,smul_mul_assoc,
    smul_mul_assoc,normalizedTrace_real_smul,he,normalizedTrace_add,Complex.add_re,
    normalizedTrace_real_smul,normalizedTrace_real_smul] at hb
  have hs := normalizedTrace_mul_re_mono h₁ hq.le_one
  have hl := normalizedTrace_mul_re_mono h₂ hq.le_one
  rw [mul_one] at hs hl
  have hp : (1-T)*(1-T) ≤ R*R := by
    apply le_trans _ hr
    have h := FineCut.contract_square ht hu
    rw [mul_sub,mul_one,sub_mul,one_mul]
    rw [←sub_nonneg]
    convert add_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h) using 1
    abel
  have hn := normalizedTrace_mul_re_mono hx hp
  rw [normalizedTrace_mul_comm X,normalizedTrace_mul_comm X] at hn
  rw [normalizedTrace_mul_comm _ (1-T),←mul_assoc] at hl
  apply le_of_mul_le_mul_left _ hv
  rw [mul_add,← mul_assoc v ((v+1)/v),mul_div_cancel₀ _ hv.ne']
  unfold leak
  linarith only [hb,mul_le_mul_of_nonneg_left (hs.trans (mass ht hu hx)) (sq_nonneg v),
    mul_le_mul_of_nonneg_left (hl.trans hn) (show 0 ≤ v+1 by positivity)]

end
end MIPStar.Connes.BroadClip
