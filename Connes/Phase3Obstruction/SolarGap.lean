import Connes.Phase3Obstruction.SolarMean

/-! Replace the global clipping threshold in SpurLocal by the
weighted second moment of the true endpoint lengths. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar

open Accel (probe coef probe_pos toll toll_pos toll_eq endpoint_mean)
open AltPort Weighted RootSOS RootSOS.Witness ShearSharp Crown FiveSharp Finset
open Microstate ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {X : CMatrix d}

set_option maxHeartbeats 950000
set_option maxRecDepth 12000

theorem spanPrice (U : Fin 6 → UnitaryMatrix d) (hp : 0 ≤ X) :
    (∑ p : Site, coef p * (span U X p * Real.sqrt (probe (endpoints U p) X))) ≤
      (631/50)*Real.sqrt (matrixCoordinateEnergy U X)*Real.sqrt (toll U X) := by
  have z := matrixCoordinateEnergy_nonneg U X
  have v := toll_pos U hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt z,Real.sq_sqrt v]
  apply le_trans (b:=(∑ p, coef p * span U X p ^ 2) * toll U X)
  · rw [toll_eq]
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · intro i _
      exact mul_nonneg (Accel.coef_pos _) (sq_nonneg _)
    · intro i _
      exact mul_nonneg (Accel.coef_pos _) (probe_pos _ hp)
    intro i _
    rw [mul_pow,mul_pow,Real.sq_sqrt (probe_pos _ hp)]
    ring
  apply mul_le_mul_of_nonneg_right _ v
  linarith only [meanSquare U X,z]

theorem shear_mean (U : Fin 6 → UnitaryMatrix d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    cost U X / 100 ≤ hsNorm (X - matrixLazyMarkov U X)^2 + 18432*toll U X := by
  let e (p : Site) := Real.sqrt (probe (endpoints U p) X)
  have he (p : Site) : |Ember.score X (endpoints U p).1 - Ember.score X (endpoints U p).2| ≤
      (17/24)*(span U X p*e p) := by
    let x := (endpoints U p).1
    let y := (endpoints U p).2
    have hn : hsNorm (act x X - act y X) ≤ 17/12 * e p := by
      have z := probe_pos (endpoints U p) hp
      have h : hsNorm (act x X - act y X)^2 ≤ 2*probe (endpoints U p) X :=
        Positive.conjugation x y hp hu
      apply le_of_sq_le_sq _ (show 0 ≤ 17/12 * e p from mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      rw [mul_pow,show e p^2 = probe (endpoints U p) X from Real.sq_sqrt z]
      linarith only [z,h]
    have hs : |step X x - step X y| ≤ 17/12 * e p := by
      rw [step_eq,step_eq]
      have a := triangle X (act x X) (act y X)
      have b := triangle X (act y X) (act x X)
      rw [hsNorm_sub_comm (act y X) (act x X)] at b
      exact abs_le.mpr ⟨by linarith only [a,b,hn],by linarith only [a,b,hn]⟩
    have k := mul_le_mul_of_nonneg_left hs (add_nonneg (step_nonneg X x) (step_nonneg X y))
    change |Ember.score X x - Ember.score X y| ≤ (17/24)*((step X x+step X y)*e p)
    rw [Ember.score,Ember.score,←step_coefficient,←step_coefficient,sub_sub_sub_cancel_left,abs_sub_comm,
      ←sub_div,sq_sub_sq,abs_div,abs_mul,abs_of_nonneg (add_nonneg (step_nonneg X x) (step_nonneg X y)),
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [k]
  have ht := endpoint_mean U pair_pos (RootSOS.ad X) (ad_kernel X) (Ember.score X)
    (k:=fun p => (17/24)*(span U X p*e p))
    (fun p => mul_nonneg (by norm_num) (mul_nonneg
      (add_nonneg (step_nonneg _ _) (step_nonneg _ _)) (Real.sqrt_nonneg _))) he (fun _ _ => rfl)
  have hv := mul_le_mul_of_nonneg_left (spanPrice U hp) (show (0:ℝ) ≤ 17/24 by norm_num)
  simp only [e,mul_left_comm (coef _) (17/24:ℝ),←mul_sum] at ht
  have eq (Y : CMatrix d) : q ((24 : ℝ) • Y) = 576 * q Y := by
    simp only [q,conjTranspose_smul,star_trivial,smul_mul_assoc,mul_smul_comm,tr_smul]
    ring
  have hE : (∑ j, q (bracket (U j).val X)) = 24 * matrixCoordinateEnergy U X := by
    simp only [port_energy,ConnesALT.energy,Nat.cast_ofNat]
    ring
  rw [movement_ad,lap_ad,pair_q,eq,hE] at ht
  have hn := matrixCoordinateEnergy_nonneg U X
  have hx := toll_pos U hp
  have hy := sq_nonneg (Real.sqrt (matrixCoordinateEnergy U X) - 3900*Real.sqrt (toll U X))
  rw [sub_sq,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt hx] at hy
  rw [cost_egy,port_markov,port_hs_sq]
  linarith only [ht,hv,hn,hx,hy,mul_nonneg
    (Real.sqrt_nonneg (matrixCoordinateEnergy U X)) (Real.sqrt_nonneg (toll U X))]

theorem shearLocal (B : Base d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    Spur.Gap B.shears (192 * Real.sqrt (shearPrice B X)) X := by
  rw [Spur.Gap,mul_pow,Real.sq_sqrt (shearPositive B hp)]
  change _ ≤ _ + 192^2 * (1/2 * toll B.shears X)
  linarith only [shear_mean B.shears hp hu]

#print axioms shearLocal
end MIPStar.Connes.Phase3Obstruction.Solar
