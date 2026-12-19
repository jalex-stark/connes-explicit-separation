import Connes.HeatTightChannels

/-!
Measure the full path against the *initial* matrix X. A heat power
increases squared distance to X by at most its defect form on X.
This follows from firmness and the positivity of that form at Y-X.
In particular no energy estimate on the intervening matrices is needed.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Heat
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {d h n s : ℕ} [NeZero d] [NeZero h] {B : Six d} {δ : ℝ}

theorem distanceHeat (U : Fin h → UnitaryMatrix d) (n : ℕ) (X Y : CMatrix d) :
    hsNorm (X - heat U n Y)^2 ≤ hsNorm (X-Y)^2 + length U n X ^ 2 := by
  let Q := Heat.step U n
  have v := Q.pos (Y-X)
  rw [Q.sub,Q.sub',Q.sub',Q.flip X Y] at v
  change 0 ≤ ((metric d).dot (Y - heat U n Y) Y - (metric d).dot (Y - heat U n Y) X)
      - ((metric d).dot (Y - heat U n Y) X - (metric d).dot (X - heat U n X) X) at v
  simp only [Form.sub,metric_self] at v
  rw [length_sq,← metric_self (X - heat U n Y),← metric_self (X-Y)]
  simp only [Form.sub,Form.sub']
  simp only [metric_self]
  rw [(metric d).flip X (heat U n Y), (metric d).flip X Y]
  have t := Thermal.firm_power U n Y
  rw [(metric d).flip] at t
  linarith only [v,t]

theorem distanceRotate (u : UnitaryMatrix d) (X Y : CMatrix d) :
    hsNorm (X - rotateMap u Y)^2 ≤ hsNorm (X-Y)^2 + disp u X^2 / 2 := by
  have t := Accel.pot_rotate u ((1/2:ℝ) • X) Y
  rw [Accel.pot,Accel.pot,Form.scale',Form.scale',disp,act_scale,
    ← smul_sub,hs_scale,hs_scale,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at t
  rw [← metric_self (X - rotateMap u Y),← metric_self (X-Y)]
  simp only [Form.sub,Form.sub']
  simp only [metric_self]
  rw [(metric d).flip X (rotateMap u Y),(metric d).flip X Y,disp]
  linarith only [t]

theorem shortSquared {U : Fin h → UnitaryMatrix d} {q : ℝ} (hn : n = 2^14)
    (g : Accel.Global U q) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    length U n X ^ 2 ≤ 202 * cost U X + 3276800*q^2 := by
  rw [hn,show (2:ℕ)^14 = 8192+8192 by decide,twice]
  have a := cap g X hx 8192
  rw [Nat.cast_ofNat] at a
  linarith only [a]

open Crown.Grid Finset

theorem radiusEstimate (x : UnitaryMatrix d) (X : CMatrix d)
    (h : Near δ (x^19) 1) (hx : matrixOpNorm X ≤ 1) :
    (∑ n : F, disp (x^n.val) X^2) ≤ (57038/100)*disp x X^2 + 114076*δ^2 := by
  let l (i : F) : ℝ := (min i.val (19-i.val) : ℕ)
  have sum : ∑ i, (l i)^2 = 570 := by unfold l; norm_cast
  have a (i : F) : disp (x^i.val) X^2 ≤ l i^2*((1501/1500)*disp x X^2) + 6004*δ^2 := by
    have t : disp (x^i.val) X ≤ l i * disp x X + 2*δ := Heat.radius x X h hx i
    linarith only [pow_le_pow_left₀ (disp_pos _ _) t 2,sq_nonneg (l i * disp x X - 3000*δ)]
  have z := sum_le_sum (s:=univ) (fun i _ => a i)
  rw [sum_add_distrib,← sum_mul,sum,sum_const,card_univ,show Fintype.card F = 19 by decide,
    nsmul_eq_mul,Nat.cast_ofNat] at z
  linarith only [z]

theorem seriesEstimate {L : Fin 5 → UnitaryMatrix d} {U : Fin 95 → UnitaryMatrix d}
    (a : Series L U δ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    cost U X ≤ 1501/1000*totalFive L X + 1501*δ^2 := by
  have t := sum_le_sum (s:=univ) (fun i _ => radiusEstimate _ X (a.order i) hx)
  rw [← a.eq (fun z => disp z X ^ 2),sum_add_distrib,← mul_sum,cost_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  norm_num at t
  unfold totalFive
  linarith only [t]

theorem distanceCycle (g : Control B δ s) (hn : n = 2^14)
    (X Y : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - B.channel n Y)^2 ≤
      hsNorm (X-Y)^2 + (10920 * cost B.G X + 6600000 * tiny s ^ 2) := by
  let Z := heat B.shears n Y
  have a := distanceHeat B.powers n X (rotateMap B.r Z)
  have b := distanceRotate B.r X Z
  have c := distanceHeat B.shears n X Y
  have u := seriesEstimate g.a X hx
  rw [total_eq] at u
  have hd := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 256)
    (g.a.order 0).pos) g.hd 2
  rw [Six.channel_eq,Six.half]
  unfold Z at a b
  linarith only [a,b,c,shortSquared hn g.u X hx, shortSquared hn g.v X hx,
    SixGap.split_cost B X,SixGap.shears_le B X,u,hd,cost_pos B.G X,cost_pos B.shears X,
    sq_nonneg (disp B.r X),sq_nonneg (tiny s)]

theorem distanceChain (g : Control B δ s) (hn : n = 2^14)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (j : ℕ) :
    hsNorm (X - Crown.chain (B.channel n) j X)^2 ≤
      j * (10920 * cost B.G X + 6600000 * tiny s ^ 2) := by
  induction j with
  | zero =>
    change hsNorm (X-X)^2 ≤ _
    rw [sub_self,hsNorm_zero,Nat.cast_zero,zero_mul,zero_pow (by decide)]
  | succ j ih =>
    rw [chain_last,Nat.cast_succ,add_mul,one_mul]
    exact (distanceCycle g hn X _ hx).trans (add_le_add ih le_rfl)

#print axioms distanceChain
end MIPStar.Connes.Phase3Obstruction
