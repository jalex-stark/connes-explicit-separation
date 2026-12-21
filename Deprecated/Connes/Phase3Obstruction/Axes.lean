import Deprecated.Connes.Phase3Obstruction.Travel

/-! Distinguish the pure rotation and the unrotated shear. In the
mixed estimate of HingeCycle they have smaller translated lengths. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted FiveSharp Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q : ℝ}

theorem axisLimits (c : Cycle B n q Z) :
    (length B.powers n (act (out B 0) (Weighted.block B n Z)) +
      length B.powers n (Weighted.block B n Z) ≤ 30000*q) ∧
    (length B.powers n (act (out B 1) (Weighted.block B n Z)) +
      length B.powers n (Weighted.block B n Z) ≤ 75000*q) := by
  let Y := Weighted.block B n Z
  have p := c.pos
  have h₀ : Compared B Y (8*q) := by
    have l : act (1 : UnitaryMatrix d) Y = Y := by
      change (1 : CMatrix d)*Y*star (1 : CMatrix d) = Y
      simp
    have m : Compared B (act 1 Y) (8*q) := Accel.from_suffix c.tests c.self 0
    rwa [l] at m
  have a : speed B.H Y ≤ 157*q := speed_after p c.after
  have w (i : Fin 4) {v u : ℝ} (hv : 0 ≤ v) (hu : 6*u^2 ≤ v^2)
      (t : speed B.H (act (out B i) Y) ≤ u*q) :
      Real.sqrt (cost B.powers (act (out B i) Y)) ≤ v*q := by
    apply Real.sqrt_le_iff.mpr
    have m := pow_le_pow_left₀ (speed_pos _ _) t 2
    rw [speed_sq,totalFive] at m
    exact ⟨by positivity,by
      linarith only [B.powers_le (act (out B i) Y),m,mul_le_mul_of_nonneg_right hu (sq_nonneg q)]⟩
  have r : speed B.H (act (out B 0) Y) ≤ 237*q :=
    (Hinge.rotate h₀ (by positivity)).trans (by linarith only [a])
  have s : speed B.H (act (out B 1) Y) ≤ 1453*q :=
    (Hinge.shear h₀ (by positivity)).trans (by linarith only [a])
  have l := w 0 (v:=590) (by norm_num) (by norm_num) r
  have m := w 1 (v:=3600) (by norm_num) (by norm_num) s
  unfold Y at l m
  constructor
  · linarith only [p,l,(c.moved_cost 0).travel,c.end_cost.travel,c.after]
  · linarith only [p,m,(c.moved_cost 1).travel,c.end_cost.travel,c.after]

theorem axisSquare (c : Cycle B n q Z) (h : Passed Z (8*q) (targetTest B))
    (hx : IsSelfAdjoint Z) (i : Fin 4) {L : ℝ} (hl : L ≤ 105000)
    (w : length B.powers n (act (out B i) (Weighted.block B n Z)) +
      length B.powers n (Weighted.block B n Z) ≤ L*q) :
    disp (B.G (Fin.natAdd 5 i)) (Weighted.block B n Z)^2 ≤
      (324*(L+153))*Real.sqrt (cost B.G Z)*q + 4500000000*q^2 := by
  have u := c.start i
  have b := localReach c h hx
  have p := c.pos
  have t := mul_le_mul u b (length_pos _ _ _) (by positivity)
  have y := mul_le_mul b w (add_nonneg (length_pos _ _ _) (length_pos _ _ _)) (by positivity)
  have g := polar (B.G (Fin.natAdd 5 i)) (X:=mid B n Z) (n:=n) (U:=B.powers)
  unfold Hinge.out at y
  rw [Weighted.block,Module.End.mul_apply] at y ⊢
  linarith only [g,t,y,pow_le_pow_left₀ (disp_pos _ _) u 2,sq_nonneg q,
    mul_le_mul_of_nonneg_right hl (sq_nonneg q)]

theorem axisGain (c : Cycle B n q Z) (h : Passed Z (8*q) (targetTest B))
    (hx : IsSelfAdjoint Z) :
    cost B.G (Weighted.block B n Z) ≤
      2850000*Real.sqrt (cost B.G Z)*q + 2^29*q^2 := by
  let Y := Weighted.block B n Z
  have a := pow_le_pow_left₀ (speed_pos _ _) (speed_after c.pos c.after) 2
  rw [speed_sq,totalFive] at a
  have u := add_le_add (axisSquare c h hx 0 (by norm_num) (axisLimits c).1)
    (add_le_add (axisSquare c h hx 1 (by norm_num) (axisLimits c).2)
      (add_le_add (localCross c h hx 2) (localCross c h hx 3)))
  have t := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  have m (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [m] at t
  simp only [first,Nat.cast_ofNat] at t
  dsimp only [Y] at t
  linarith only [t,a,u,sq_nonneg q,mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) c.pos]

#print axioms axisGain
end MIPStar.Connes.Phase3Obstruction
