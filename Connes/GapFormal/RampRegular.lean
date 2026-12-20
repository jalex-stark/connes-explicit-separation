import Connes.GapFormal.RampAverage

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Integrability of hard spectral
cutoffs, including zero eigenvalues and finite mixtures. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

open Finset (univ)

/-- The weighted hard cutoff can be paired with any continuous matrix test
in eq:scalederivative. This avoids requiring continuity at spectral thresholds. -/
def Regular (Z : ℝ → Op ι) : Prop :=
  ∀ C : ℝ → Op ι, Continuous C →
    IntervalIntegrable (fun u => volumeWeight u * tr (Z u * C u)) MeasureTheory.volume 0 1

/-- In eq:scalederivative the singular weight is bounded on the support of each flag. -/
lemma flag_int {y : ℝ} (hy : 0 ≤ y) {g : ℝ → ℝ} (c : Continuous g) :
    IntervalIntegrable (fun u => volumeWeight u * (flag y u * g u)) MeasureTheory.volume 0 1 := by
  let r := fun u => volumeWeight (max (knot y) u) * g u
  have cr : Continuous r := by
    apply Continuous.mul _ c
    unfold volumeWeight
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun u => pow_ne_zero _ ((knot_pos hy).trans_le (le_max_left _ u)).ne'
  have e : (fun u => volumeWeight u * (flag y u * g u)) = (Ici (knot y)).indicator r := by
    funext u
    by_cases h : knot y ≤ u
    · simp only [Set.indicator_of_mem (mem_Ici.mpr h),r,max_eq_right h,flag,if_pos h,one_mul]
    · simp only [Set.indicator_of_notMem (mt mem_Ici.mp h),flag,if_neg h,zero_mul,mul_zero]
  rw [e,intervalIntegrable_iff]
  exact ((intervalIntegrable_iff.mp (cr.intervalIntegrable 0 1))).indicator measurableSet_Ici

/-- The averaged finite sum in eq:scalederivative is integrated term by term. -/
lemma finite_int {A : Type} [Fintype A] (v : A → ℝ → ℝ)
    (h : ∀ i, IntervalIntegrable (v i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun u => ∑ i, v i u) MeasureTheory.volume 0 1 := by
  rw [show (fun u => ∑ i, v i u) = ∑ i, v i from funext fun u => (Finset.sum_apply ..).symm]
  exact IntervalIntegrable.sum univ (fun i _ => h i)

/-- Regularity for the actual hard cutoff of a positive matrix (eq:scalederivative). -/
theorem regular_hard {X : Op ι} (a : 0 ≤ X) : Regular (hard a) := by
  let P := fun i : ι => act a fun j => if i = j then 1 else 0
  have e (u : ℝ) : hard a u = ∑ i, flag (root (eig a i)) u • P i := by
    simp only [P,hard,← map_smul,← map_sum]
    apply congrArg (act a)
    funext i
    simp [Finset.sum_apply]
  intro C c
  simp only [e,Finset.sum_mul,smul_mul_assoc,tr_sum,tr_smul,Finset.mul_sum]
  apply finite_int (fun i u => volumeWeight u * (flag (root (eig a i)) u * tr (P i * C u)))
  exact fun i => flag_int (root_pos (eig_nonneg a i)) (continuous_tr (continuous_const.mul c))

/-- Regularity is preserved by the finite averages of eq:scalederivative. -/
theorem regular_bary {A : Type} [Fintype A] (d : Draw A) {f : A → ℝ → Op ι}
    (z : ∀ i, Regular (f i)) : Regular (bary d f) := by
  intro C c
  simp only [bary,mix,Finset.sum_mul,smul_mul_assoc,tr_sum,tr_smul,Finset.mul_sum]
  apply finite_int (fun i u => volumeWeight u * (d.w i * tr (f i u * C u)))
  intro i
  simp_rw [mul_left_comm (volumeWeight _) (d.w i)]
  exact (z i C c).const_mul _

#print axioms regular_hard
#print axioms regular_bary
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
