import Connes.Phase3Obstruction.LedgerShear

/-! Retain two displacement scales when summing over powers as in
SmallBill. The conjugating letter y and the three other motions
now contribute separately to the cost of the random walk. -/
namespace MIPStar.Connes.Phase3Obstruction.Ledger
open AltPort Crown Crown.Grid ConnesSeven Weighted Accel Hinge Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 980000
noncomputable section
variable {d : ℕ} {D : CMatrix d} {x y : ℝ} {B : Base d}

structure Motion (B : Base d) (D : CMatrix d) (x y : ℝ) : Prop where
  a : disp B.a D ≤ x
  r : disp B.r D ≤ x
  t : disp B.t D ≤ x
  y : disp B.y D ≤ y

theorem sumPower (u : UnitaryMatrix d) (c : ℝ)
    (h : ∀ j : F, disp (u^j.val) D ≤ j.val*x+c) :
    ∑ j : F, disp (u^j.val) D ^ 2 ≤ 2109*x^2+342*c*x+19*c^2 := by
  have m : ∑ j : F, (j.val:ℝ)^2 = 2109 := by norm_cast
  have n : ∑ j : F, (j.val:ℝ) = 171 := by norm_cast
  apply (sum_le_sum (s:=univ) fun j _ => pow_le_pow_left₀ (disp_pos _ _) (h j) 2).trans_eq
  have a (j : F) : ((j.val:ℝ)*x+c)^2 = (j.val:ℝ)^2*x^2 + (j.val:ℝ)*(2*c*x) + c^2 := by ring
  simp only [a,←sum_mul,sum_add_distrib,m,n,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [Nat.cast_ofNat]
  ring

theorem powerCost (u : Motion B D x y) :
    4*cost B.powers D ≤ 127*x^2+284/5*x*y+52/5*y^2 := by
  have a (j : F) : disp (B.a^j.val) D ≤ j.val*x+0 := by
    rw [add_zero]
    exact (disp_pow _ _ _).trans (mul_le_mul_of_nonneg_left u.a (by positivity))
  have b (j : F) : disp (B.b^j.val) D ≤ j.val*x+2*y := by
    rw [Base.b,← ad_pow]
    exact (ad_disp _ _ _).trans (by linarith only [u.y,a j])
  have c (j : F) : disp (B.c^j.val) D ≤ j.val*x+4*y := by
    rw [Base.c,← ad_pow]
    exact (ad_disp _ _ _).trans (by linarith only [u.y,b j])
  have d1 (j : F) : disp (B.d1^j.val) D ≤ j.val*x+(4*y+2*x) := by
    rw [Base.d1,← ad_pow]
    exact (ad_disp _ _ _).trans (by linarith only [u.r,c j])
  have e (j : F) : disp (B.e^j.val) D ≤ j.val*x+(4*y+2*x) := by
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

theorem shearCost (u : Motion B D x y) : 4*cost B.shears D ≤ 485/10*x^2 := by
  have hu : disp B.u D ≤ 3*x := (ad_disp _ _ _).trans (by linarith only [u.r,u.t])
  have hv : disp B.v D ≤ 3*x := (ad_disp _ _ _).trans (by rw [disp_inv];linarith only [u.r,u.t])
  have hp : disp B.p D ≤ 8*x := (disp_ck _ _ _).trans (by linarith only [u.t,hu])
  have hq : disp B.q D ≤ 12*x := (disp_ck _ _ _).trans (by linarith only [hu,hv])
  have hvt : disp (ck B.v B.t) D ≤ 8*x := (disp_ck _ _ _).trans (by linarith only [hv,u.t])
  have k := cost_sum B.shears D
  have v (f : Fin 6 → ℝ) : ∑ i, f i = f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    rfl
  rw [v,Nat.cast_ofNat] at k
  have t := add_le_add (pow_le_pow_left₀ (disp_pos _ _) u.t 2)
    (add_le_add (pow_le_pow_left₀ (disp_pos _ _) hp 2)
    (add_le_add (pow_le_pow_left₀ (disp_pos _ _) hq 2)
    (add_le_add (pow_le_pow_left₀ (disp_pos _ _) hu 2)
    (add_le_add (pow_le_pow_left₀ (disp_pos _ _) hv 2)
      (pow_le_pow_left₀ (disp_pos _ _) hvt 2)))))
  have h := k.symm.trans_le t
  linarith only [h]

def path (n : ℕ) (x y : ℝ) :=
  ((n:ℝ)+1)*(351/4*x^2+142/5*x*y+26/5*y^2)+2*x^2

theorem Motion.pathBound (u : Motion B D x y) (n : ℕ) :
    Model.pathFee B D n ≤ path n x y := by
  have h : 0 ≤ (n:ℝ)+1 := by positivity
  unfold Model.pathFee path
  linarith only [mul_le_mul_of_nonneg_left (powerCost u) h,
    mul_le_mul_of_nonneg_left (shearCost u) h,pow_le_pow_left₀ (disp_pos _ _) u.r 2]

#print axioms Motion.pathBound
end
end MIPStar.Connes.Phase3Obstruction.Ledger
