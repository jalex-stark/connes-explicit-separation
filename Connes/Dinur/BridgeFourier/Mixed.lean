import Connes.Dinur.BridgeFourier.Matrix

/-!
# Subspace inspection for two arbitrary finite vector spaces

Only the fields' characteristics must agree. The exposure matrices have all
ranks and the probing maps are independent uniform surjections.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFourier
open Finset Module
open scoped Classical

lemma rate_nonneg (Y W : Type) [Fintype Y] [Fintype W] [Nonempty Y] [Nonempty W] :
    0 ≤ rate Y W := by
  have h (X : Type) [Fintype X] [Nonempty X] : (1 : ℝ) ≤ Fintype.card X := by
    exact_mod_cast (show 1 ≤ Fintype.card X from Fintype.card_pos)
  exact div_nonneg (sub_nonneg.mpr (h W)) (sub_nonneg.mpr (h Y))

/-- Turn any variance contraction into a bound on the missed joint mass.
The success event may be a strict subset of the zero set. -/
theorem missed {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (f : X → ℝ) (g : Y → ℝ) (pass : Y → Prop) {δ : ℝ} (hd : 0 ≤ δ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ y, pass y → g y = 0)
    (hm : mean g = mean f) (hv : variance g ≤ δ * variance f) :
    mean (fun y => bit (pass y)) * mean f ≤ δ * (1 - mean (fun y => bit (pass y))) := by
  let w := mean (fun y => bit (pass y))
  have hw : mean (fun y => bit (¬ pass y)) = 1 - w := by
    have e (y) : bit (¬ pass y) = 1 - bit (pass y) := by
      by_cases h : pass y <;> simp [h]
    unfold w
    simp_rw [e]
    unfold mean
    rw [sum_sub_distrib, mul_sub]
    have ho : (Fintype.card Y : ℝ)⁻¹ * (∑ _ : Y, (1 : ℝ)) = 1 := mean_const 1
    rw [ho]
  have hn : 0 ≤ 1 - w := by
    rw [← hw]
    unfold mean
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => by unfold bit; split <;> simp)
  have h0 : 0 ≤ mean f :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => (hf i).1)
  have hu : variance f ≤ mean f := by
    unfold variance
    exact (sub_le_self _ (sq_nonneg _)).trans (mean_mono fun i => by
      rw [sq]
      exact mul_le_of_le_one_right (hf i).1 (hf i).2)
  have h2 : mean (fun y => g y ^ 2) ≤ mean f ^ 2 + δ * mean f := by
    have h := hv.trans (mul_le_mul_of_nonneg_left hu hd)
    unfold variance at h
    rw [hm] at h
    linarith
  have hc := support_bound g (fun y => ¬pass y) (1-w)
    (fun y hy => hz y (not_not.mp hy)) hw.le
  rw [hm] at hc
  have h := hc.trans (mul_le_mul_of_nonneg_left h2 hn)
  change w * mean f ≤ δ * (1-w)
  rcases h0.eq_or_lt with he | he
  · rw [← he, mul_zero]
    exact mul_nonneg hd hn
  apply le_of_mul_le_mul_right _ he
  linarith

section two
variable {K V Y W L U Z R : Type}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup W] [Module K W]
  [Field L] [AddCommGroup U] [Module L U] [AddCommGroup Z] [Module L Z]
  [AddCommGroup R] [Module L R]
  [Fintype (Onto K Y W)] [Fintype (Onto L Z R)]

/-- Average only over independent uniform surjections, retaining both exposure maps. -/
def inspect (u : ((V →ₗ[K] W) × (U →ₗ[L] R)) → ℝ)
    (hg : (V →ₗ[K] Y) × (U →ₗ[L] Z)) : ℝ :=
  mean (fun tu : Onto K Y W × Onto L Z R =>
    u (tu.1.val.comp hg.1, tu.2.val.comp hg.2))

variable [CharP K 2] [CharP L 2] [Finite V] [Finite U]
  [Fintype Y] [Fintype W] [Fintype Z] [Fintype R]
  [Fintype (V →ₗ[K] W)] [Fintype (V →ₗ[K] Y)]
  [Fintype (U →ₗ[L] R)] [Fintype (U →ₗ[L] Z)]
  [Nonempty (Onto K Y W)] [Nonempty (Onto L Z R)]

set_option maxHeartbeats 1200000 in
/-- Exact mean and variance contraction on a genuine mixed pair of matrix spaces. -/
theorem mixed (u : ((V →ₗ[K] W) × (U →ₗ[L] R)) → ℝ) :
    mean (inspect (Y := Y) (Z := Z) u) = mean u ∧
    variance (inspect (Y := Y) (Z := Z) u) ≤ max (rate Y W) (rate Z R) * variance u := by
  letI := dualEnum K (V →ₗ[K] W)
  letI := dualEnum K (V →ₗ[K] Y)
  letI := dualEnum L (U →ₗ[L] R)
  letI := dualEnum L (U →ₗ[L] Z)
  have hi := Probe.incidence_prod
    (matrixProbe (K := K) (Y := Y) (W := W) V)
    (matrixProbe (K := L) (Y := Z) (W := R) U)
    matrix_incidence matrix_incidence
  exact Probe.contract _ u hi

/-- If all inspected completions pass, the average failure at those probes is zero.
This yields the fixed-play inequality of the inspection argument. -/
theorem mixed_missed (u : ((V →ₗ[K] W) × (U →ₗ[L] R)) → ℝ)
    (pass : ((V →ₗ[K] Y) × (U →ₗ[L] Z)) → Prop)
    (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ hg, pass hg → ∀ T : Onto K Y W, ∀ S : Onto L Z R,
      u (T.val.comp hg.1, S.val.comp hg.2) = 0) :
    mean (fun hg => bit (pass hg)) * mean u ≤
      max (rate Y W) (rate Z R) * (1 - mean (fun hg => bit (pass hg))) := by
  obtain ⟨hm, hv⟩ := mixed (Y := Y) (Z := Z) u
  refine missed u _ pass (le_max_of_le_left (rate_nonneg Y W)) hu ?_ hm hv
  intro hg h
  simp [inspect, hz hg h]

end two
#print axioms mixed
#print axioms mixed_missed
end MIPStar.Connes.Dinur.BridgeFourier
