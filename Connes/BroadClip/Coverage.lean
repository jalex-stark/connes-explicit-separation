module

public import Connes.BroadClip.Expense

@[expose] public section
/-! Transport coverage through a family of arbitrary positive contractions,
then charge each soft compression and each final threshold. -/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis Refine
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d n h : ℕ} {U : Fin h → UnitaryMatrix d} {β m t : ℝ}

def deficit (P : Fin n → CMatrix d) :=
  (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, P i : CMatrix d)⁺).re

theorem transport (c : Channel U β) (P : Fin n → CMatrix d) (hp : ∀ i, 0 ≤ P i) :
    deficit (fun i => c.F (P i)) ≤ deficit P := by
  let Y := (1/2:ℝ) • (1:CMatrix d) - ∑ i, P i
  have hy : IsSelfAdjoint Y :=
    (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (zero_le_one : (0:CMatrix d) ≤ 1)).isSelfAdjoint.sub
      (isSelfAdjoint_sum _ fun i _ => (hp i).isSelfAdjoint)
  have ht := Cooling.preserved c hy
  unfold Y at ht
  rw [map_sub,← Complex.coe_smul (1/2:ℝ), map_smul, c.unital,map_sum,Complex.coe_smul] at ht
  exact ht

theorem move (P Q : Fin n → CMatrix d) (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i) :
    deficit Q ≤ deficit P + ∑ i, (normalizedTrace (P i-Q i)⁺).re := by
  let Y := (1/2:ℝ) • (1:CMatrix d) - ∑ i, P i
  let R := fun i => P i-Q i
  have hy : IsSelfAdjoint Y :=
    (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (zero_le_one : (0:CMatrix d) ≤ 1)).isSelfAdjoint.sub
      (isSelfAdjoint_sum _ fun i _ => (hp i).isSelfAdjoint)
  have hr (i) : IsSelfAdjoint (R i) := (hp i).isSelfAdjoint.sub (hq i).isSelfAdjoint
  have hz : (1/2:ℝ) • (1:CMatrix d) - ∑ i, Q i = Y + ∑ i, R i := by
    unfold R Y
    rw [Finset.sum_sub_distrib]
    abel
  unfold deficit
  rw [hz]
  exact (normalizedTrace_posPart_add_le hy (isSelfAdjoint_sum _ fun i _ => hr i)).trans
    (add_le_add le_rfl (normalizedTrace_posPart_sum_le Finset.univ R (fun i _ => hr i)))

theorem cut (X : Fin n → CMatrix d) (hp : ∀ i, 0 ≤ X i) (hu : ∀ i, X i ≤ 1)
    (hm : 0 < m) (ht : t ≤ 1-m) :
    deficit (fun i => matrixSpectralCut (X i) t) ≤
      deficit X + m⁻¹ * (∑ i, Pulse.variance (X i)) := by
  refine (move X _ hp (fun i => (matrixSpectralCut_isStarProjection
    (hp i).isSelfAdjoint.isHermitian t).nonneg)).trans (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Radius.trace_cut (hp i) (hu i) hm ht

theorem bound_mass [NeZero d] {r : ℝ} {X : Fin n → CMatrix d}
    (hs : (∑ i, X i) ≤ r • (1:CMatrix d)) :
    ∑ i, (normalizedTrace (X i)).re ≤ r := by
  have h := normalizedTrace_re_mono hs
  rwa [normalizedTrace_sum,Complex.re_sum,normalizedTrace_real_smul,
    normalizedTrace_one,Complex.one_re,mul_one] at h

theorem expense [NeZero d] {r v a b k : ℝ} (Z X : Fin n → CMatrix d)
    (hz : ∀ i, 0 ≤ Z i) (hx : ∀ i, 0 ≤ X i) (hv : 0 < v)
    (hs : (∑ i, X i) ≤ r • (1:CMatrix d)) (hab : 3/2 ≤ k*(b-a)) :
    deficit (fun i => pressed (Z i) a k (X i)) ≤ deficit X +
      (v*r + ((v+1)/v) * ∑ i, leak (lower (Z i) b k) (X i)) := by
  have ht (i : Fin n) := window_positive (hz i) a b k
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    charge (ht i).1 (ht i).2.1 (hx i) (window_bound (hz i) hab) hv
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at h
  exact (move X _ hx (fun i => pressed_pos (hz i) (hx i) a k)).trans
    (add_le_add le_rfl (h.trans (add_le_add (mul_le_mul_of_nonneg_left (bound_mass hs) hv.le) le_rfl)))

end
end MIPStar.Connes.BroadClip
