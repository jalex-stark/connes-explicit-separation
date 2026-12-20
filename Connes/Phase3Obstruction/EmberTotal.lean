import Connes.Phase3Obstruction.EmberReach

/-! Repeat RayTotal at 5600. The two normalized tolerances differ by a factor of 16/5. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open Flint (Shift shortSquared lampShort)
open AltPort Crown Heat Weighted Hinge
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X : CMatrix d}

open Comet (joint joint_op retain)
open Ray (Regular)
open Variance (Bridges)
open Steep (Bound)
open Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable [NeZero d] {B : Six d} {δ : ℝ} {s : ℕ}

theorem jointTotal (l : Shift B.shears (3/5*tiny s))
    (u : Bound B.powers ((5/16*tiny s))) (gv : Regular B δ)
    (hd : 640*δ ≤ (5/16*tiny s)) (hl : s+2 ≤ 76)
    (hn : n = 5600) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    let Z := B.half n X
    let Y := B.channel n X
    ∑ i : Fin 4, disp (B.G (Fin.natAdd 5 i)) Y ^ 2 ≤
      1612*length B.powers n Z*tiny s + 190000*tiny s^2 := by
  let Z := B.half n X
  let Y := B.channel n X
  let f (i : Fin 4) := B.G (Fin.natAdd 5 i)
  have hz : matrixOpNorm Z ≤ 1 := rotate_op _ (heat_op _ _ hx)
  have hy : matrixOpNorm Y ≤ 1 := heat_op _ _ hz
  have e : cost B.powers Y ≤ 43*(5/16*tiny s)^2 := settled (by omega) u hl hz
  have a (i : Fin 4) :
      disp (f i) Y ^ 2 ≤ (19*tiny s)^2 + 2*(19*tiny s)*length B.powers n Z +
        2*(metric d).dot (Z-Y) (act (f i)⁻¹ Y) := by
    have t : disp (f i) Z ≤ 19*tiny s := start gv l hn (by omega) (by linarith only [hd,tiny_shift s 2]) hx i
    exact (retain (U:=B.powers) (n:=n) (X:=Z) (f i)).trans (by
      change disp (f i) Z ^ 2 + 2*disp (f i) Z*length B.powers n Z +
        2*(metric d).dot (Z-Y) (act (f i)⁻¹ Y) ≤ _
      linarith only [pow_le_pow_left₀ (disp_pos _ _) t 2,
        mul_le_mul_of_nonneg_right t (length_pos B.powers n Z)])
  have k := split hn u hl hz (joint_op B hy) (joint_cost gv.series gv gv.bridges hy hd e)
  change 4*(metric d).dot (Z-Y) (joint B Y) ≤ _ at k
  have eq : joint B Y = (1/4:ℝ) • ((act (f 0)⁻¹ Y + act (f 1)⁻¹ Y) +
      (act (f 2)⁻¹ Y + act (f 3)⁻¹ Y)) := rfl
  rw [eq,Form.scale',Form.add',Form.add',Form.add'] at k
  change (∑ i : Fin 4, disp (f i) Y ^ 2) ≤ _
  have m (F : Fin 4 → ℝ) : ∑ i, F i = F 0 + (F 1 + (F 2 + F 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [m]
  linarith only [k,a 0,a 1,a 2,a 3,sq_nonneg (tiny s)]

theorem gain (g : Control B (9/2*δ) s) (v₁ : Shift B.shears (3/5*tiny s))
    (u₁ : Bound B.powers ((5/16*tiny s))) (gv : Regular B δ)
    (hd : 640*δ ≤ (5/16*tiny s)) (hl : s+2 ≤ 76)
    (hn : n = 5600) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (c : ℕ)
    (b : length B.powers n (B.half n X) ≤ c*Real.sqrt (cost B.G X) + 900*tiny s) :
    cost B.G (B.channel n X) ≤
      45*(c:ℝ)*Real.sqrt (cost B.G X)*tiny s + 55000*tiny s^2 := by
  let Y := B.channel n X
  have e : cost B.powers Y ≤ 43*(5/16*tiny s)^2 := by
    rw [show Y = B.channel n X from rfl,Six.channel_eq]
    exact settled (by omega) u₁ hl (rotate_op _ (heat_op _ _ hx))
  have a := g.a.after (show Real.sqrt (cost B.powers Y) ≤ 15*tiny s from
    Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
      linarith only [e,sq_nonneg (tiny s),sq_nonneg (tiny s)]⟩)
  have u := jointTotal v₁ u₁ gv hd hl hn X hx
  have t := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  simp only [first,Nat.cast_ofNat] at t
  unfold totalFive at a
  dsimp only [Y] at t
  dsimp only at u
  linarith only [t,a,u,sq_nonneg (tiny s),mul_le_mul_of_nonneg_right b (tiny_pos s).le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (mul_nonneg (Real.sqrt_nonneg (cost B.G X)) (tiny_pos s).le)]

#print axioms gain
end MIPStar.Connes.Phase3Obstruction.Ember
