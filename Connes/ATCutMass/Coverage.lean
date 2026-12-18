module

public import Connes.SchurCut.Budget

@[expose] public section
/-! The SchurCut coverage estimate at mass 160/101 and radius at most 1/512. -/
namespace MIPStar.Connes.ATCutMass
open ThomGame.Analysis
open Refine (cap cap_pos)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d n : ℕ} {D F P : Fin n → CMatrix d} {s γ q : ℝ}

open Occupied (W)

open SchurCut (K K_le keep_pos charge deficit)

theorem kept_mass [NeZero d] (hg : 0 < γ) (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1)
    (hm : (normalizedTrace (1-∑ i, D i)).re ≤ γ/2)
    (hs : 0 ≤ s) (hb : s ≤ 1/16) (hl : s^2 = 2*γ)
    (hf : ∀ i, IsStarProjection (F i)) (hr : ∀ i, (D i).rank ≤ (F i).rank)
    (ht : ∑ i, (normalizedTrace (F i)).re ≤ 160/101) :
    (normalizedTrace (1-∑ i, K (D i) s)).re ≤ 19/8*γ := by
  have hd1 (i : Fin n) : D i ≤ 1 :=
    (Finset.single_le_sum (f := D) (fun j _ => hd j) (Finset.mem_univ i)).trans hu
  have h := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => charge (hd i) (hd1 i) hs hb (hf i) (hr i)
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,hl] at h
  simp only [normalizedTrace_sub,Complex.sub_re,normalizedTrace_sum,Complex.re_sum,
    normalizedTrace_one,Complex.one_re] at hm ⊢
  have hγ : γ ≤ 1/512 := by linarith only [pow_le_pow_left₀ hs hb 2,hl]
  have hh : ∑ i, (normalizedTrace (F i)).re - ∑ i, (normalizedTrace (D i)).re ≤ 75/128 := by
    linarith only [hm,ht,hγ]
  linarith only [hm,h,hg,mul_le_mul_of_nonneg_left hh (show 0 ≤ 8/5*(2*γ) by positivity)]

theorem coverage [NeZero d]
    (hg : 0 < γ) (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1)
    (hm : (normalizedTrace (1-∑ i, D i)).re ≤ γ/2)
    (hs : 0 ≤ s) (hb : s ≤ 1/16) (hl : s^2 = 2*γ)
    (hf : ∀ i, IsStarProjection (F i)) (hr : ∀ i, (D i).rank ≤ (F i).rank)
    (ht : ∑ i, (normalizedTrace (F i)).re ≤ 160/101) (hp : ∀ i, IsStarProjection (P i))
    (hv : ∑ i, (normalizedTrace (W (D i) s * (1-P i))).re ≤ q) :
    (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, P i)⁺).re ≤ 19/16*γ+8/5*q := by
  have hk (i : Fin n) : 0 ≤ K (D i) s := keep_pos _ _
  have hd1 (i : Fin n) : D i ≤ 1 :=
    (Finset.single_le_sum (f := D) (fun j _ => hd j) (Finset.mem_univ i)).trans hu
  have hv' := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => deficit (hd i) (hd1 i) (hp i) hb
  rw [←Finset.mul_sum] at hv'
  have h := kept_mass hg hd hu hm hs hb hl hf hr ht
  have hu' := (Finset.sum_le_sum (s := Finset.univ) fun i _ => K_le (hd i) s).trans hu
  have ha : 0 ≤ (1/2:ℝ) • (1-∑ i, K (D i) s) := smul_nonneg (by norm_num) (sub_nonneg.mpr hu')
  have hc (i : Fin n) := (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (hk i)).isSelfAdjoint.sub
    (hp i).isSelfAdjoint
  have hx := normalizedTrace_posPart_add_le ha.isSelfAdjoint
    (isSelfAdjoint_sum Finset.univ (fun i _ => hc i))
  have hy := normalizedTrace_posPart_sum_le Finset.univ _ (fun i _ => hc i)
  rw [(CFC.posPart_eq_self _).mpr ha,normalizedTrace_real_smul] at hx
  have he : (1/2:ℝ) • (1:CMatrix d) - ∑ i, P i =
      (1/2:ℝ) • (1-∑ i, K (D i) s) + ∑ i, ((1/2:ℝ) • K (D i) s-P i) := by
    rw [smul_sub,Finset.sum_sub_distrib,← Finset.smul_sum]
    abel
  rw [he]
  refine hx.trans (add_le_add ?_ (hy.trans (hv'.trans (mul_le_mul_of_nonneg_left hv (by norm_num)))))
  linarith only [h]

end
end MIPStar.Connes.ATCutMass
