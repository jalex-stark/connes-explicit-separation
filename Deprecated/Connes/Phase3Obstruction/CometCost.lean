import Deprecated.Connes.Phase3Obstruction.CometJoint

/-! Sum the individual powers using ChainTight. The three large
costs are charged separately as the exceptional lamps are distinct. -/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open AltPort Crown Crown.Grid Weighted Heat ConnesSeven Finset
open Variance (Bridges)
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Six d} {X : CMatrix d} {δ q : ℝ} {u : UnitaryMatrix d} {j : Fin 5}

theorem sum_term (a : Series B.H B.powers δ) (hx : matrixOpNorm X ≤ 1)
    (hd : 2048*δ ≤ q) (h : Shift B δ q X u j) :
    ∑ i, ∑ n : F, term B X u j i n ^ 2 ≤ 7760000*q^2 := by
  have hp := (a.order j).pos
  have x := (a.order j).conj u
  rw [ad_pow,ad_one] at x
  have v := disp_pow (ad u (B.H j)) 0 X
  rw [pow_zero,Nat.cast_zero,zero_mul] at v
  have y : disp (ad u (B.H j) ^ 19) X ≤ 2*δ := by linarith only [x.disp hx,v]
  rw [Finset.sum_comm]
  simp only [term,ite_pow,zero_pow (by decide : 2 ≠ 0),sum_ite_eq',mem_univ,if_true,
    exceptional,ad_pow]
  linarith only [tightOrbit (ad u (B.H j)) X,pow_le_pow_left₀ (disp_pos _ _) y 2,
    pow_le_pow_left₀ (disp_pos _ _) h.except 2,
    pow_le_pow_left₀ (show 0 ≤ 2048*δ by positivity) hd 2,sq_nonneg q]

variable [NeZero d]
theorem joint_cost (a : Series B.H B.powers δ) (g : Moves B δ) (p : Bridges B δ)
    (hx : matrixOpNorm X ≤ 1) (hd : 2048*δ ≤ q) (he : cost B.powers X ≤ 43*q^2) :
    16*cost B.powers (joint B X) ≤ 80000*q^2 := by
  obtain ⟨t,u,v⟩ := shifts g p hx hd he
  have e := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun n _ =>
    entry g t u v hx i n
  have k (Y : CMatrix d) : ∑ i, ∑ n : F, disp (B.H i ^ n.val) Y^2 =
      380*cost B.powers Y := by
    rw [←a.eq (fun z => disp z Y ^ 2),cost_sum]
    norm_num
  have r := (Equiv.sum_comp turn (fun i => ∑ n : F, disp (B.H i ^ n.val) X^2)).trans (k X)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,
    show Fintype.card F = 19 by decide,nsmul_eq_mul,Nat.cast_ofNat] at e
  have hp := g.cycle.pos
  linarith only [e,k X,k (joint B X),r,sum_term a hx hd t,sum_term a hx hd u,sum_term a hx hd v,
    he,pow_le_pow_left₀ (show 0 ≤ 2048*δ by positivity) hd 2,sq_nonneg q]

#print axioms joint_cost
end MIPStar.Connes.Phase3Obstruction.Comet
