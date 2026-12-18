module

public import Connes.HingeReach
public import Connes.HingeSpin
public import Connes.HeatPolar

@[expose] public section
/-! HINGE §4. Assemble the observations at a cycle. Only four
translations of the output occur in the new term. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Heat Weighted Finset
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q : ℝ}

structure Cycle (B : Base d) (n : ℕ) (q : ℝ) (Z : CMatrix d) : Prop where
  pos : 0 ≤ q
  lamp : Contract B.powers n q Z
  root : Contract B.shears n q Z
  mid_cost : Contract B.powers n q (mid B n Z)
  end_cost : Contract B.powers n q (Weighted.block B n Z)
  moved_cost : ∀ i, Contract B.powers n q (act (out B i) (Weighted.block B n Z))
  other : B.Other (mid B n Z) (9*(17*q))
  tests : Passed (Weighted.block B n Z) (8*q) (propagation B)
  self : IsSelfAdjoint (Weighted.block B n Z)

namespace Cycle
variable (c : Cycle B n q Z)
include c

theorem start (i : Fin 4) : disp (B.G (Fin.natAdd 5 i)) (mid B n Z) ≤ 153*q := by
  rw [show (153:ℝ)*q = 9*(17*q) by ring]
  fin_cases i
  · exact c.other.1
  · exact c.other.2.1
  · exact c.other.2.2.1
  · exact c.other.2.2.2

theorem after : Real.sqrt (cost B.powers (Weighted.block B n Z)) ≤ 17*q :=
  c.mid_cost.close

theorem shifted (i : Fin 4) :
    length B.powers n (act (out B i) (Weighted.block B n Z)) +
      length B.powers n (Weighted.block B n Z) ≤ 105000*q := by
  linarith only [c.pos,c.after,moved c.tests c.self c.pos c.after i,
    c.end_cost.travel,(c.moved_cost i).travel]

theorem other_sq (i : Fin 4) :
    disp (B.G (Fin.natAdd 5 i)) (Weighted.block B n Z)^2 ≤
      52000000*Real.sqrt (cost B.G Z)*q + 4400000000*q^2 := by
  have b := (reach c.lamp c.root).2
  exact scalar (disp_pos _ _) (length_pos _ _ _) (add_nonneg (length_pos _ _ _) (length_pos _ _ _))
    (Real.sqrt_nonneg _) c.pos (polar _ (X:=mid B n Z) (n:=n) (U:=B.powers))
    (c.start i) b (c.shifted i)

theorem gain : cost B.G (Weighted.block B n Z) ≤
    5780000*Real.sqrt (cost B.G Z)*q + 2^29*q^2 := by
  let Y := Weighted.block B n Z
  have a := pow_le_pow_left₀ (speed_pos _ _) (speed_after c.pos c.after) 2
  rw [speed_sq,totalFive] at a
  have u := sum_le_sum (s:=univ) (fun i _ => c.other_sq i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at u
  have t := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  simp only [first,Nat.cast_ofNat] at t
  dsimp only [Y] at t
  linarith only [t,a,u,sq_nonneg q,mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) c.pos]

#print axioms shifted
#print axioms gain
end Cycle
end MIPStar.Connes.Hinge
