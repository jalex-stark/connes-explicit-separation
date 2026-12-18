import Connes.MatrixSupport.Trace
import Connes.SchurCut.Shift

/-! The sum of omitted traces depends on the difference between total
rank and total mass. The lower spectral components cost half their mass. -/
namespace MIPStar.Connes.SchurCut
open MIPStar.Connes.MatrixSupport
open AltPort
open Refine (cap cap_pos)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d n : ℕ} {D P F : CMatrix d} {s γ : ℝ}

def K (D : CMatrix d) (s : ℝ) : CMatrix d := keep (CFC.sqrt D) s

theorem K_le (hd : 0 ≤ D) (s : ℝ) : K D s ≤ D := by
  have h := keep_le (CFC.sqrt_nonneg D) s
  rwa [CFC.sqrt_mul_sqrt_self D hd] at h

theorem charge (hd : 0 ≤ D) (hu : D ≤ 1) (hs : 0 ≤ s) (hb : s ≤ 1/16)
    (hf : IsStarProjection F) (hr : D.rank ≤ F.rank) :
    (normalizedTrace D).re - (normalizedTrace (K D s)).re ≤
      8/5*s^2*((normalizedTrace F).re-(normalizedTrace D).re) := by
  let X := CFC.sqrt D
  have hx : 0 ≤ X := CFC.sqrt_nonneg _
  have hk : X.rank ≤ F.rank := by
    rw [show X = _ from matrix_sqrt_eq_cfc_real hd]
    exact (matrix_cfc_rank_le hd.isSelfAdjoint.isHermitian _ Real.sqrt_zero).trans hr
  have ht := matrixProjection_rank_trace_mono (matrixRealSupport_isStarProjection X) hf
    ((matrix_cfc_rank_le hx.isSelfAdjoint.isHermitian _ (by norm_num)).trans hk)
  have he : X*X = D := CFC.sqrt_mul_sqrt_self _ hd
  have hl := normalizedTrace_re_mono (kept hx (he.trans_le hu) hs hb)
  rw [he,normalizedTrace_add,normalizedTrace_add,Complex.add_re,Complex.add_re,
    normalizedTrace_real_smul,normalizedTrace_real_smul] at hl
  change (normalizedTrace D).re - (normalizedTrace (keep X s)).re ≤ _
  linarith only [hl,mul_le_mul_of_nonneg_left ht (show 0 ≤ 8/5*s^2 by positivity)]

theorem deficit (hd : 0 ≤ D) (hu : D ≤ 1) (hp : IsStarProjection P) (hs : s ≤ 1/16) :
    (normalizedTrace ((1/2:ℝ) • K D s-P)⁺).re ≤
      8/5*(normalizedTrace (Occupied.W D s*(1-P))).re := by
  have ha := (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (keep_pos (CFC.sqrt D) s)).isSelfAdjoint
  have hn := smul_nonneg (by norm_num : (0:ℝ) ≤ 8/5) (Occupied.W_pos D s)
  have hh := star_left_conjugate_nonneg hn (1-P)
  rw [hp.one_sub.isSelfAdjoint.star_eq] at hh
  have ht := normalizedTrace_posPart_mono (ha.sub hp.isSelfAdjoint) hh.isSelfAdjoint
    (shift (CFC.sqrt_nonneg D) ((CFC.sqrt_mul_sqrt_self D hd).trans_le hu) hp hs)
  rw [(CFC.posPart_eq_self _).mpr hh,normalizedTrace_mul_comm _ (1-P),← mul_assoc,
    hp.one_sub.isIdempotentElem.eq,normalizedTrace_mul_comm,smul_mul_assoc,
    normalizedTrace_real_smul] at ht
  exact ht

variable {D F : Fin n → CMatrix d} [NeZero d]

theorem kept_mass (hg : 0 < γ) (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1)
    (hm : (normalizedTrace (1-∑ i, D i)).re ≤ γ/2)
    (hs : 0 ≤ s) (hb : s ≤ 1/16) (hl : s^2 = 2*γ)
    (hf : ∀ i, IsStarProjection (F i)) (hr : ∀ i, (D i).rank ≤ (F i).rank)
    (ht : ∑ i, (normalizedTrace (F i)).re ≤ 2) :
    (normalizedTrace (1-∑ i, K (D i) s)).re ≤ 15/4*γ := by
  have hd1 (i : Fin n) : D i ≤ 1 :=
    (Finset.single_le_sum (f := D) (fun j _ => hd j) (Finset.mem_univ i)).trans hu
  have h := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => charge (hd i) (hd1 i) hs hb (hf i) (hr i)
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,hl] at h
  simp only [normalizedTrace_sub,Complex.sub_re,normalizedTrace_sum,Complex.re_sum,
    normalizedTrace_one,Complex.one_re] at hm ⊢
  have hγ : γ ≤ 1/512 := by linarith only [pow_le_pow_left₀ hs hb 2,hl]
  have hh : ∑ i, (normalizedTrace (F i)).re - ∑ i, (normalizedTrace (D i)).re ≤ 257/256 := by
    linarith only [hm,ht,hγ]
  linarith only [hm,h,hg,mul_le_mul_of_nonneg_left hh (show 0 ≤ 8/5*(2*γ) by positivity)]

end
end MIPStar.Connes.SchurCut
