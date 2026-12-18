module

public import Connes.MatrixSupport.Spectral
public import Connes.Moment.Fourth
public import Connes.GyzInterface

/-! Clipping the signed sum yields an operator contraction and a
remainder whose mean square is at most 3/16 times the identity. -/

@[expose] public section
namespace MIPStar.Connes.Moment
open MIPStar.Connes.MatrixSupport

open AltPort
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {ι : Type*} [Fintype ι] {d : ℕ}

theorem clamp_loss (x : ℝ) : (x - realNormClamp 1 x)^2 ≤ (1/16)*x^4 := by
  by_cases hl : x ≤ -1
  · rw [realNormClamp,min_eq_right (hl.trans (by norm_num)),max_eq_left hl]
    have h := pow_le_pow_left₀ (show 0 ≤ -1-x by linarith only [hl])
      (show -1-x ≤ x^2/4 by nlinarith only [sq_nonneg (x+2)]) 2
    linarith only [h]
  by_cases hh : 1 ≤ x
  · rw [realNormClamp,min_eq_left hh,max_eq_right (by norm_num)]
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hh)
      (show x-1 ≤ x^2/4 by nlinarith only [sq_nonneg (x-2)]) 2
    linarith only [h]
  rw [realNormClamp,min_eq_right (not_le.mp hh).le,max_eq_right (not_le.mp hl).le,
    sub_self,zero_pow (by decide : 2 ≠ 0)]
  positivity

noncomputable abbrev tail (A : CMatrix d) := A - cfc (realNormClamp 1) A

theorem tail_square {A : CMatrix d} (ha : IsSelfAdjoint A) :
    tail A * tail A ≤ (1/16:ℝ) • (A*A*(A*A)) := by
  have he : cfc (fun x : ℝ => (x - realNormClamp 1 x)^2) A ≤
      cfc (fun x : ℝ => (1/16)*x^4) A := by
    apply cfc_mono _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
    exact fun x _ => clamp_loss x
  rw [cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _),
    cfc_pow_id (R := ℝ) A 4 ha,
    cfc_pow (fun x : ℝ => x - realNormClamp 1 x) 2 A (A.finite_real_spectrum.continuousOn _),
    cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ A ha,show (4:ℕ) = 2*2 by decide, pow_mul] at he
  simpa only [pow_two] using he

theorem self_adjoint {X : ι → CMatrix d} (h : ∀ i, IsSelfAdjoint (X i)) (ε : ι → Bool) :
    IsSelfAdjoint (finiteSignSum X ε) := by
  change star (finiteSignSum X ε) = finiteSignSum X ε
  simp only [finiteSignSum,star_sum,star_smul,star_trivial,(h _).star_eq]

theorem tail_total [DecidableEq ι] {X : ι → CMatrix d} (h : ∀ i, IsSelfAdjoint (X i))
    (hu : (∑ i, X i * X i) ≤ 1) :
    (∑ ε : ι → Bool, tail (finiteSignSum X ε) * tail (finiteSignSum X ε)) ≤
      ((Fintype.card (ι → Bool) : ℝ)*(3/16)) • (1 : CMatrix d) := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun ε _ => tail_square (self_adjoint h ε)
  rw [← Finset.smul_sum, ← Fintype.card_smul_expect (fun ε => (finiteSignSum X ε * finiteSignSum X ε) *
    (finiteSignSum X ε * finiteSignSum X ε)),
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul] at ht
  have hb := smul_le_smul_of_nonneg_left (fourth h hu)
    (by positivity : (0:ℝ) ≤ (1/16)*(Fintype.card (ι → Bool) : ℝ))
  rw [smul_smul] at hb
  exact ht.trans (hb.trans_eq (by congr 1; ring))

end MIPStar.Connes.Moment
