import Connes.Phase3Obstruction.CapeTransfer

/-! Revisit Accel.ShearMean with the positive-contraction comparison.
Use a stronger relative coefficient at the price of a larger absolute
tolerance. It gives shorter travel in the weighted path. -/
namespace MIPStar.Connes.Phase3Obstruction.Spur

open Accel (probe coef probe_pos toll toll_pos toll_root endpoint_mean)
open AltPort Weighted RootSOS RootSOS.Witness ShearSharp Crown FiveSharp Finset
open Microstate ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {X : CMatrix d}

theorem shear_mean (U : Fin 6 → UnitaryMatrix d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    cost U X / 100 ≤ hsNorm (X - matrixLazyMarkov U X)^2 + 187272*toll U X := by
  let R := 20 * Real.sqrt (matrixCoordinateEnergy U X)
  let e (p : Site) := Real.sqrt (probe (endpoints U p) X)
  have he (p) : |clip X R (endpoints U p).1 - clip X R (endpoints U p).2| ≤
      (17/12)*R*e p := by
    have hr : 0 ≤ R := by unfold R; positivity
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
    rw [clip,clip,sub_sub_sub_cancel_left,abs_sub_comm]
    exact (clip_bound hr (step_nonneg _ _) (step_nonneg _ _)).trans
      ((mul_le_mul_of_nonneg_left hs hr).trans_eq (by ring))
  have hr : 0 ≤ R := by unfold R; positivity
  have ht := endpoint_mean U pair_pos (RootSOS.ad X) (ad_kernel X) (clip X R)
    (k:=fun p => (17/12)*R*e p) (fun _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    he (clip_short U X)
  have hv : (∑ p, coef p * ((17/12)*R*e p)) ≤ (17/12)*R*Real.sqrt (toll U X) := by
    simp_rw [mul_left_comm (coef _) ((17/12)*R)]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (toll_root U hp) (by positivity)
  have eq (Y : CMatrix d) : q ((24 : ℝ) • Y) = 576 * q Y := by
    simp only [q,conjTranspose_smul,star_trivial,smul_mul_assoc,mul_smul_comm,tr_smul]
    ring
  have hE : (∑ j, q (bracket (U j).val X)) = 24 * matrixCoordinateEnergy U X := by
    simp only [port_energy,ConnesALT.energy,Nat.cast_ofNat]
    ring
  rw [movement_ad,lap_ad,pair_q,eq,hE] at ht
  unfold R at ht hv
  have hn := matrixCoordinateEnergy_nonneg U X
  have hx := toll_pos U hp
  have hy := sq_nonneg (Real.sqrt (matrixCoordinateEnergy U X) - 12400*Real.sqrt (toll U X))
  rw [sub_sq,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt hx] at hy
  rw [cost_egy,port_markov,port_hs_sq]
  linarith only [ht,hv,hn,hx,hy,mul_nonneg
    (Real.sqrt_nonneg (matrixCoordinateEnergy U X)) (Real.sqrt_nonneg (toll U X))]

def Gap {h : ℕ} (U : Fin h → UnitaryMatrix d) (q : ℝ) (X : CMatrix d) :=
  cost U X / 100 ≤ hsNorm (X - matrixLazyMarkov U X)^2 + q^2

theorem shearLocal (B : Base d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    Gap B.shears (612 * Real.sqrt (shearPrice B X)) X := by
  rw [Gap,mul_pow,Real.sq_sqrt (shearPositive B hp)]
  change _ ≤ _ + 612^2 * (1/2 * toll B.shears X)
  linarith only [shear_mean B.shears hp hu]

#print axioms shearLocal
end MIPStar.Connes.Phase3Obstruction.Spur
