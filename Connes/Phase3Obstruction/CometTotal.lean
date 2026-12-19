import Connes.Phase3Obstruction.CometCross

/-!
Retain the translated pairing from Firm. Apply Cauchy–Schwarz
only to the sum of all four pairings.
-/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open AltPort Crown Heat Weighted Hinge
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X : CMatrix d}

private theorem actionSquare (x : UnitaryMatrix d) (X : CMatrix d) :
    disp x X ^ 2 = 2*((metric d).dot X X - (metric d).dot (act x X) X) := by
  rw [disp,← metric_self,Form.sub,Form.sub',Form.sub',act_dot,
    (metric d).flip X (act x X)]
  ring

theorem retain [NeZero d] [NeZero h] (x : UnitaryMatrix d) :
    let Y := heat U n X
    disp x Y ^ 2 ≤ disp x X ^ 2 + 2 * disp x X * length U n X +
      2*(metric d).dot (X-Y) (act x⁻¹ Y) := by
  let Y := heat U n X
  let Q := act x⁻¹ Y
  have m := (dot_cs (act x X-X) (X-Y)).trans
    (mul_le_mul_of_nonneg_left (dist U n X) (hsNorm_nonneg _))
  have f : (metric d).dot Y Y ≤ (metric d).dot X Y := by
    rw [metric_self]
    exact Thermal.firm_power U n X
  rw [Form.sub,Form.sub',Form.sub'] at m

  change disp x Y ^ 2 ≤ disp x X ^ 2 + 2*disp x X*length U n X +
    2*(metric d).dot (X-Y) Q
  rw [actionSquare,actionSquare,act_adj x Y Y]
  rw [act_adj x X Y] at m
  change _ ≤ disp x X * length U n X at m
  rw [Form.sub (metric d) X Y Q]
  linarith only [m,f]

open Variance (Bridges)
open Steep (Bound)
open Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable [NeZero d] {B : Six d} {δ : ℝ} {s : ℕ}

theorem total (g : Control B δ s) (l : Scale.Shift B.shears (tiny s))
    (u : Bound B.powers (tiny (s+1))) (p : Bridges B δ)
    (hd : 2048*δ ≤ tiny (s+1)) (hl : s+1 ≤ 76)
    (hn : n = 2^14) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    let Z := B.half n X
    let Y := B.channel n X
    ∑ i : Fin 4, disp (B.G (Fin.natAdd 5 i)) Y ^ 2 ≤
      2658*length B.powers n Z*tiny s + 1440000*tiny s^2 := by
  let Z := B.half n X
  let Y := B.channel n X
  let f (i : Fin 4) := B.G (Fin.natAdd 5 i)
  have hz : matrixOpNorm Z ≤ 1 := rotate_op _ (heat_op _ _ hx)
  have hy : matrixOpNorm Y ≤ 1 := heat_op _ _ hz
  have e : cost B.powers Y ≤ 43*tiny (s+1)^2 := settled (by omega) u hl hz
  have a (i : Fin 4) :
      disp (f i) Y ^ 2 ≤ (51*tiny s)^2 + 2*(51*tiny s)*length B.powers n Z +
        2*(metric d).dot (Z-Y) (act (f i)⁻¹ Y) := by
    have t : disp (f i) Z ≤ 51*tiny s := Scale.start g l hn hx i
    exact (retain (U:=B.powers) (n:=n) (X:=Z) (f i)).trans (by
      change disp (f i) Z ^ 2 + 2*disp (f i) Z*length B.powers n Z +
        2*(metric d).dot (Z-Y) (act (f i)⁻¹ Y) ≤ _
      linarith only [pow_le_pow_left₀ (disp_pos _ _) t 2,
        mul_le_mul_of_nonneg_right t (length_pos B.powers n Z)])
  have k := split hn u hl hz (joint_op B hy) (joint_cost g.a g.m p hy hd e)
  change 4*(metric d).dot (Z-Y) (joint B Y) ≤ _ at k
  have eq : joint B Y = (1/4:ℝ) • ((act (f 0)⁻¹ Y + act (f 1)⁻¹ Y) +
      (act (f 2)⁻¹ Y + act (f 3)⁻¹ Y)) := rfl
  rw [eq,Form.scale',Form.add',Form.add',Form.add'] at k
  change (∑ i : Fin 4, disp (f i) Y ^ 2) ≤ _
  have m (F : Fin 4 → ℝ) : ∑ i, F i = F 0 + (F 1 + (F 2 + F 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [m]
  linarith only [k,a 0,a 1,a 2,a 3,sq_nonneg (tiny s)]

#print axioms total
end MIPStar.Connes.Phase3Obstruction.Comet
