import Connes.Phase3Obstruction.Tip

/-!
Refine the estimate in Accel.SharpCharge by summing the individual
displacements. The powers cost their exponent plus the conjugating
letters from Accel.Moves. Also weight the extra translation in
HingePot independently of the full preceding trajectory.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Crown.Grid ConnesSeven Weighted Accel Hinge Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 820000
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d}

theorem sumPower (x : UnitaryMatrix d) (c : ℝ)
    (h : ∀ j : F, disp (x^j.val) D ≤ (j.val+c)*ε) :
    ∑ j : F, disp (x^j.val) D ^ 2 ≤ (2109+342*c+19*c^2)*ε^2 := by
  have m : ∑ j : F, (j.val:ℝ)^2 = 2109 := by norm_cast
  have n : ∑ j : F, (j.val:ℝ) = 171 := by norm_cast
  apply (sum_le_sum (s:=univ) fun j _ => pow_le_pow_left₀ (disp_pos _ _) (h j) 2).trans_eq
  have a (j : F) : ((j.val:ℝ)+c)^2 = (j.val:ℝ)^2 + (j.val:ℝ)*(2*c) + c^2 := by ring
  simp only [mul_pow,←sum_mul,a,sum_add_distrib,m,n,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [Nat.cast_ofNat]
  ring

theorem powerCost (u : Raw B D ε) : 4*cost B.powers D ≤ 1942/10*ε^2 := by
  have a (j : F) : disp (B.a^j.val) D ≤ (j.val+(0:ℝ))*ε := by
    rw [add_zero]
    exact (disp_pow _ _ _).trans (mul_le_mul_of_nonneg_left u.a (by positivity))
  have b (j : F) : disp (B.b^j.val) D ≤ (j.val+(2:ℝ))*ε := by
    rw [Base.b,← ad_pow]
    exact (ad_disp _ _ _).trans (by linarith only [u.y,a j])
  have c (j : F) : disp (B.c^j.val) D ≤ (j.val+(4:ℝ))*ε := by
    rw [Base.c,← ad_pow]
    exact (ad_disp _ _ _).trans (by linarith only [u.y,b j])
  have d1 (j : F) : disp (B.d1^j.val) D ≤ (j.val+(6:ℝ))*ε := by
    rw [Base.d1,← ad_pow]
    exact (ad_disp _ _ _).trans (by linarith only [u.r,c j])
  have e (j : F) : disp (B.e^j.val) D ≤ (j.val+(6:ℝ))*ε := by
    rw [Base.e,← ad_pow]
    exact (ad_disp _ _ _).trans (by rw [disp_inv]; linarith only [u.r,c j])
  have k := B.sum_pow (fun x => disp x D ^ 2)
  rw [cost_sum] at k
  have v (f : Fin 5 → ℝ) : ∑ i, f i = f 0+(f 1+(f 2+(f 3+f 4))) := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    rfl
  rw [v,Nat.cast_ofNat] at k
  have z := add_le_add (sumPower _ _ a) (add_le_add (sumPower _ _ b)
    (add_le_add (sumPower _ _ c) (add_le_add (sumPower _ _ d1) (sumPower _ _ e))))
  have h := k.trans_le z
  linarith only [h]

theorem shearCost (u : Raw B D ε) : 4*cost B.shears D ≤ 485/10*ε^2 := by
  have k := cost_sum B.shears D
  have v (f : Fin 6 → ℝ) : ∑ i, f i = f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    rfl
  rw [v,Nat.cast_ofNat] at k
  have t := add_le_add (pow_le_pow_left₀ (disp_pos _ _) u.t 2)
    (add_le_add (pow_le_pow_left₀ (disp_pos _ _) u.p 2)
    (add_le_add (pow_le_pow_left₀ (disp_pos _ _) u.q 2)
    (add_le_add (pow_le_pow_left₀ (disp_pos _ _) u.u 2)
    (add_le_add (pow_le_pow_left₀ (disp_pos _ _) u.v 2)
      (pow_le_pow_left₀ (disp_pos _ _) u.vt 2)))))
  have h := k.symm.trans_le t
  linarith only [h]

theorem billSmall (u : Raw B D ε) (n : ℕ) : bill B D n ≤ (243*(n:ℝ)+2)*ε^2 := by
  have h := Nat.cast_nonneg (α:=ℝ) n
  unfold bill
  linarith only [mul_le_mul_of_nonneg_left (powerCost u) h,
    mul_le_mul_of_nonneg_left (shearCost u) h,pow_le_pow_left₀ (disp_pos _ _) u.r 2,
    mul_nonneg h (sq_nonneg ε)]

theorem shiftBudget (x : UnitaryMatrix d) (D X : CMatrix d) (hx : hsNorm X ≤ hsNorm D) :
    pot D (act x X) ≤ 101/100*pot D X + 202*disp x D^2 := by
  have h := triangle (act x X) (act x D) D
  rw [← map_sub,act_norm] at h
  have e := pow_le_pow_left₀ (hsNorm_nonneg _) h 2
  rw [pot_eq,pot_eq,act_norm,disp]
  linarith only [e,sq_nonneg (hsNorm (X-D) - 100*hsNorm (act x D-D)),
    pow_le_pow_left₀ (hsNorm_nonneg _) hx 2]

variable {i k n : ℕ} [NeZero d]

theorem probeBudget (hi : i ≤ k) (B : Base d) (D : CMatrix d) (j : Fin 4) (t : Fin (n+1)) :
    pot D (probeAt B n i j t D) ≤
      (101/100*k+1:ℝ)*bill B D n + 202*disp (out B j) D^2 := by
  let X := (Weighted.block B n ^ i) D
  have a := shiftBudget (out B j) D X (((sound_block B n).pow i).hs _)
  have u := (pot_blocks B D n i).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (bill_pos _ _ _))
  have b := pot_track B D (act (out B j) X) (1,t)
  change pot D (probeAt B n i j t D) ≤ pot D (act (out B j) X)+bill B D n at b
  change pot D X ≤ _ at u
  linarith only [u,a,b]

#print axioms probeBudget
#print axioms billSmall
end MIPStar.Connes.Phase3Obstruction.Central
