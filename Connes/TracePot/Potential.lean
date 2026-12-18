import Connes.MatrixSupport.Trace
import Connes.TracePot.Projection

/-!
# Clipped trace as a selection potential

The potential saturates at 5/16 and has a quarter-unit buffer above
the eligibility cut 1/16. The positive-part loss against the buffer
is controlled by the projection inequality.
-/
namespace MIPStar.Connes.TracePot
open MIPStar.Connes.MatrixSupport
open AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} [NeZero d] {S F p : CMatrix d}
  {η ρ : ℝ} {k : Permit.Allowance d ρ} {U : Fin h → UnitaryMatrix d}

def cap (d : ℕ) : CMatrix d := (5/16:ℝ) • (1:CMatrix d)

omit [NeZero d] in
theorem cap_nonneg : 0 ≤ cap d := smul_nonneg (by norm_num) zero_le_one

def potential (S : CMatrix d) : ℝ :=
  (normalizedTrace S).re - (normalizedTrace (S-cap d)⁺).re

omit [NeZero d] in
theorem start : potential (0:CMatrix d) = 0 := by
  rw [potential,zero_sub,(CFC.posPart_eq_zero_iff _ (cap_nonneg (d:=d)).isSelfAdjoint.neg).mpr
    (neg_nonpos.mpr (cap_nonneg (d:=d))),sub_self]

theorem upper (hs : 0 ≤ S) : potential S ≤ 5/16 := by
  have hu := normalizedTrace_mul_le_posPart (hs.isSelfAdjoint.sub (cap_nonneg (d:=d)).isSelfAdjoint)
    (zero_le_one : (0:CMatrix d) ≤ 1) le_rfl
  rw [mul_one,normalizedTrace_sub,Complex.sub_re] at hu
  have hc : (normalizedTrace (cap d)).re = 5/16 := by
    rw [cap,normalizedTrace_real_smul,normalizedTrace_one,Complex.one_re,mul_one]
  unfold potential
  linarith only [hu,hc]

omit [NeZero d] in
theorem buffer (hs : 0 ≤ S) :
    S-cap d+(1/4:ℝ) • matrixClosedLowSpectralCut S (1/16) ≤ (S-cap d)⁺ := by
  have he : S-cap d = cfc (fun x : ℝ => x-5/16) S := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ => 5/16) S continuous_id.continuousOn
      continuous_const.continuousOn,cfc_const _ S hs.isSelfAdjoint,cfc_id' ℝ S hs.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one,cap]
  rw [he,matrixClosedLowSpectralCut,←cfc_const_mul _ _ S (S.finite_real_spectrum.continuousOn _),
    ←cfc_add S _ _ (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _),
    matrix_posPart_eq_cfc,←cfc_comp' (fun x : ℝ => max x 0) (fun x => x-5/16) S
      (by fun_prop) (by fun_prop) hs.isSelfAdjoint]
  apply cfc_mono _ (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _)
  intro x _
  split_ifs with hx
  · exact le_max_of_le_right (by linarith only [hx.2])
  simpa only [mul_zero,add_zero] using le_max_left (x-5/16) (0:ℝ)

omit [NeZero d] in
theorem cost (hs : 0 ≤ S) (hf : IsStarProjection F) :
    (normalizedTrace (S+F-cap d)⁺).re ≤ (normalizedTrace (S-cap d)⁺).re +
      (normalizedTrace (F-(1/4:ℝ) • matrixClosedLowSpectralCut S (1/16))⁺).re := by
  let L := matrixClosedLowSpectralCut S (1/16)
  have hl := matrixClosedLowSpectralCut_isStarProjection S (1/16)
  have hb : S+F-cap d ≤ (S-cap d)⁺ + (F-(1/4:ℝ) • L) := by
    have ha := add_le_add_left (buffer hs) (F-(1/4:ℝ) • L)
    simpa only [L,show ∀ A B C D : CMatrix d, A-B+C+(D-C) = A+D-B from by
      intros; abel] using ha
  have ha := (CFC.posPart_nonneg (S-cap d)).isSelfAdjoint
  have hc := hf.isSelfAdjoint.sub
    (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) hl.nonneg).isSelfAdjoint
  have hh := normalizedTrace_posPart_mono
    ((hs.isSelfAdjoint.add hf.isSelfAdjoint).sub (cap_nonneg (d:=d)).isSelfAdjoint) (ha.add hc) hb
  have ht := normalizedTrace_posPart_add_le ha hc
  rw [(CFC.posPart_eq_self _).mpr (CFC.posPart_nonneg (S-cap d))] at ht
  exact hh.trans ht

theorem increment (a : Wide.Next η U k S p F) (hs : 0 ≤ S) :
    5/32 * (normalizedTrace F).re ≤ potential (S+F) - potential S := by
  have ho : (normalizedTrace (Wide.outside S*F)).re ≤ 9/32 * (normalizedTrace F).re := by
    have hp := (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ a.eligible.proj.nonneg)).1
    linarith only [Survey.product_bound (Wide.outside_proj S) a.eligible.proj a.corrected.1,
      hp,a.eligible.leak,a.close,a.mass.1]
  unfold Wide.outside at ho
  rw [potential,potential,normalizedTrace_add,Complex.add_re]
  linarith only [ho,cost hs a.corrected.1,projection a.corrected.1
    (matrixClosedLowSpectralCut_isStarProjection S (1/16))]

end
end MIPStar.Connes.TracePot
