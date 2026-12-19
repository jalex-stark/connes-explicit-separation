import Connes.Phase3Obstruction.FlintCost

/-! Use CometCross with the shorter tail, pricing the lamp channel at one quarter of the shear scale. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open AltPort Crown Weighted Heat
open Steep (Bound)
open Comet (settled)
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d h n s : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

theorem first_length (U : Fin h → UnitaryMatrix d) (hn : n = 5600) (X : CMatrix d) :
    length U 2280 X ≤ length U n X := by
  apply (sq_le_sq₀ (length_pos _ _ _) (length_pos _ _ _)).mp
  rw [show 2280 = (1140:ℕ)+1140 by decide,show n = 2800+2800 by omega,twice,twice]
  apply sub_le_sub_left
  have h : heat U 2800 X = heat U 1660 (heat U 1140 X) := by
    rw [show (2800:ℕ) = 1660+1140 by decide,heat,pow_add,Module.End.mul_apply]
  rw [h]
  exact pow_le_pow_left₀ (hsNorm_nonneg _) (matrixLazyMarkov_pow_hsNorm_le _ _ _) _

theorem split (hn : n = 5600) (g : Bound U (tiny (s+2))) (hl : s+2 ≤ 76)
    {X D : CMatrix d} (hx : matrixOpNorm X ≤ 1) (hd : matrixOpNorm D ≤ 1)
    (he : 16*cost U D ≤ 81000*tiny (s+2)^2) :
    4*(metric d).dot (X-heat U n X) D ≤
      566*length U n X*tiny s + 60000*tiny s^2 := by
  let W := heat U 2280 X
  have hp := (tiny_pos s).le
  have p : 16*tiny (s+2)^2 = tiny s^2 := by
    have t : 4*tiny (s+2) = tiny s := by simpa only [show (2:ℝ)^2=4 by norm_num] using tiny_shift s 2
    rw [← t]; ring
  have c₁ : 4*length U 2280 D ≤ 566*tiny s := by
    have t := Steep.capAt (n:=2280) g D hd 1140 (by decide)
    rw [Nat.cast_ofNat] at t
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [t,he,p,sq_nonneg (tiny s)]
  have c₂ : 4*length U 3320 D ≤ 610*tiny s := by
    have t := Steep.capAt (n:=3320) g D hd 1660 (by decide)
    rw [Nat.cast_ofNat] at t
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [t,he,p,sq_nonneg (tiny s)]
  have c₃ : length U 3320 W ≤ 95*tiny s := by
    have t := Steep.capAt (n:=3320) g W (heat_op _ _ hx) 1660 (by decide)
    rw [Nat.cast_ofNat] at t
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [t,settled (n:=2280) le_rfl g hl hx,p,sq_nonneg (tiny s)]
  have u := mul_le_mul (first_length U hn X) c₁
    (mul_nonneg (by norm_num) (length_pos _ _ _)) (length_pos _ _ _)
  have v := mul_le_mul c₃ c₂ (mul_nonneg (by norm_num) (length_pos _ _ _)) (by positivity)
  have w : heat U n X = heat U 3320 W := by
    rw [show n = 3320 + 2280 by omega,heat,pow_add,Module.End.mul_apply]
  rw [w,show X-heat U 3320 W = (X-W)+(W-heat U 3320 W) by abel,Form.add]
  linarith only [u,v,Heat.cs U 2280 X D,Heat.cs U 3320 W D,sq_nonneg (tiny s)]

#print axioms split
end MIPStar.Connes.Phase3Obstruction.Flint
