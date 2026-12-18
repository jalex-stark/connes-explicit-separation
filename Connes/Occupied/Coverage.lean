module

public import Connes.Occupied.Budget

@[expose] public section
/-! Coverage at one half from a weighted aggregate test. -/
namespace MIPStar.Connes.Occupied
open ThomGame.Analysis
open Refine (cap cap_pos)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d n : ℕ} {D F P : Fin n → CMatrix d} {s γ q : ℝ}

def W (D : CMatrix d) (s : ℝ) : CMatrix d :=
  cap (CFC.sqrt D) s * cap (CFC.sqrt D) s

theorem W_pos (D : CMatrix d) (s : ℝ) : 0 ≤ W D s := by
  unfold W
  rw [←sq]
  exact (cap_pos _ _).isSelfAdjoint.sq_nonneg

theorem W_le {D : CMatrix d} (hd : 0 ≤ D) (hs : 0 ≤ s) : W D s ≤ D := by
  let X := CFC.sqrt D
  have hx : 0 ≤ X := CFC.sqrt_nonneg _
  have h (x : ℝ) (ht : x ∈ spectrum ℝ X) : max (x-s) 0 * max (x-s) 0 ≤ x*x :=
    mul_self_le_mul_self (le_max_right _ _) (max_le (sub_le_self _ hs) (spectrum_nonneg_of_nonneg hx ht))
  have he := cfc_mono (a:=X) h (X.finite_real_spectrum.continuousOn _)
    (X.finite_real_spectrum.continuousOn _)
  rw [cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ X hx.isSelfAdjoint,show X*X = D from CFC.sqrt_mul_sqrt_self _ hd] at he
  exact he

theorem coverage [NeZero d]
    (hg : 0 < γ) (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1)
    (hm : (normalizedTrace (1-∑ i, D i)).re ≤ γ/2)
    (hs : 0 ≤ s) (hb : s ≤ 1/8) (hl : s^2 = 2*γ)
    (hf : ∀ i, IsStarProjection (F i)) (hr : ∀ i, (D i).rank ≤ (F i).rank)
    (ht : ∑ i, (normalizedTrace (F i)).re ≤ 8/3) (hp : ∀ i, IsStarProjection (P i))
    (hv : ∑ i, (normalizedTrace (W (D i) s * (1-P i))).re ≤ q) :
    (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, P i)⁺).re ≤ 5/2*γ+5*q := by
  have hk (i : Fin n) : 0 ≤ K (D i) s := keep_pos _ _
  have hd1 (i : Fin n) : D i ≤ 1 :=
    (Finset.single_le_sum (f := D) (fun j _ => hd j) (Finset.mem_univ i)).trans hu
  have hv' := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => deficit (hd i) (hd1 i) (hp i) s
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
end MIPStar.Connes.Occupied
