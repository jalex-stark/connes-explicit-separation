module

public import Connes.Accel.EndpointMean
public import Connes.Accel.Path

@[expose] public section
/-! A pointwise shear gap with error proportional to the mean
weighted squared endpoint error of the exact SOS. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Weighted RootSOS RootSOS.Witness ShearSharp Crown FiveSharp Finset
open Microstate ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {X : CMatrix d}

theorem shear_mean (U : Fin 6 → UnitaryMatrix d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    cost U X / 200 ≤ hsNorm (X - matrixLazyMarkov U X)^2 + 131072*toll U X := by
  let R := 20 * Real.sqrt (matrixCoordinateEnergy U X)
  let e (p : Site) := Real.sqrt (probe (endpoints U p) X)
  have he (p) : WeightedNear X (e p) (endpoints U p).1 (endpoints U p).2 :=
    (sq_le_sq₀ (hsNorm_nonneg _) (Real.sqrt_nonneg _)).mp
      ((sq_le_price _ _ hp hu).trans_eq (Real.sq_sqrt (probe_pos _ hp)).symm)
  have hr : 0 ≤ R := by unfold R; positivity
  have ht := endpoint_mean U pair_pos (RootSOS.ad X) (ad_kernel X) (clip X R)
    (k:=fun p => 2*R*e p) (fun _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    (fun p => clip_at hp.isSelfAdjoint (he p) hr) (clip_short U X)
  have hv : (∑ p, coef p * (2*R*e p)) ≤ 2*R*Real.sqrt (toll U X) := by
    simp_rw [mul_left_comm (coef _) (2*R)]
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
  have hy := sq_nonneg (Real.sqrt (matrixCoordinateEnergy U X) - 4300*Real.sqrt (toll U X))
  rw [sub_sq,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt hx] at hy
  rw [cost_egy,port_markov,port_hs_sq]
  linarith only [ht,hv,hn,hx,hy,mul_nonneg
    (Real.sqrt_nonneg (matrixCoordinateEnergy U X)) (Real.sqrt_nonneg (toll U X))]

#print axioms shear_mean
end MIPStar.Connes.Accel
