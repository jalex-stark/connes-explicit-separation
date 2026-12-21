import Deprecated.Connes.Phase3Obstruction.RayMoves

/-!
Apply CometJoint and CometCost with the refined permutation estimate. Only one exceptional term can
occur on any fixed power, so the three squared exceptional
displacements can be paid separately in the total.
-/
namespace MIPStar.Connes.Phase3Obstruction.Ray
open AltPort Crown Crown.Grid Weighted Heat ConnesSeven Finset
open Variance (Bridges Motion)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Six d} {X Z : CMatrix d} {δ q : ℝ} {u : UnitaryMatrix d} {j : Fin 5}

open Comet (Shift joint term price translate rest sum_term)

theorem entry (g : Regular B δ) (t : Shift B δ q X B.t 3) (u : Shift B δ q X B.u 4)
    (v : Shift B δ q X B.v 2) (hx : matrixOpNorm X ≤ 1) (i : Fin 5) (n : F) :
    16*disp (B.H i ^ n.val) (joint B X)^2 ≤
      6/5*((term B X B.t 3 i n)^2 + (term B X B.u 4 i n)^2 + (term B X B.v 2 i n)^2) +
      30*(3*disp (B.H i ^ n.val) X^2 + disp (B.H (turn i) ^ n.val) X^2 + (612*δ)^2) := by
  have e : (term B X B.t 3 i n + term B X B.u 4 i n + term B X B.v 2 i n)^2 =
      (term B X B.t 3 i n)^2 + (term B X B.u 4 i n)^2 + (term B X B.v 2 i n)^2 := by
    fin_cases i <;> simp +decide [term]
  have a : disp (ad B.r (B.H i ^ n.val)) X ≤ disp (B.H (turn i) ^ n.val) X + 72*δ := by
    rw [ad_pow]
    linarith only [g.oa.pos,((g.permutes i).pow n.val).disp hx,
      mul_le_mul_of_nonneg_right (Residue.val_bound n) g.oa.pos]
  rw [←e]
  apply Comet.price (disp_pos _ _)
  linarith only [a,translate B X (B.H i ^ n.val),rest t hx i n,rest u hx i n,rest v hx i n]

variable [NeZero d]
theorem joint_cost (a : Series B.H B.powers δ) (g : Regular B δ) (p : Bridges B δ)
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
  have hp := g.oa.pos
  linarith only [e,k X,k (joint B X),r,sum_term a hx hd t,sum_term a hx hd u,sum_term a hx hd v,
    he,pow_le_pow_left₀ (show 0 ≤ 2048*δ by positivity) hd 2,sq_nonneg q]

#print axioms joint_cost
end
end MIPStar.Connes.Phase3Obstruction.Ray
