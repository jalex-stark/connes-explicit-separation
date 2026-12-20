import Connes.Phase3Obstruction.EmberCost

/-! Use CometCross with the shorter tail, pricing the lamp channel at one quarter of the shear scale. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open AltPort Crown Weighted Heat
open Steep (Bound)

set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d h n s : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

theorem settled (hn : 2280 ≤ n) (g : Bound U ((5/16*tiny s))) (hr : s+2 ≤ 76)
    {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) :
    cost U (heat U n X) ≤ 43*(5/16*tiny s)^2 := by
  have m : cost U X ≤ 1 := by
    rw [cost_egy]
    exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
      ((pow_le_pow_left₀ (hsNorm_nonneg _) ((hsNorm_le_matrixOpNorm X).trans hx) 2).trans_eq
        (one_pow _))
  have e : (41/43:ℝ)^n ≤ ((5/16*tiny s))^2 := by
    apply (Comet.decay hn).trans
    apply le_trans (b:=(tiny (s+2))^2)
    · rw [tiny_pow]
      exact tiny_anti (by omega)
    · exact pow_le_pow_left₀ (tiny_pos _).le (by linarith only [tiny_shift s 2,(tiny_pos s).le]) 2
  have a := mul_le_of_le_one_right (show (0:ℝ) ≤ (41/43)^n by positivity)
    (show cost U X - 42*(5/16*tiny s)^2 ≤ 1 by linarith only [m,sq_nonneg ((5/16*tiny s))])
  linarith only [Steep.total g X hx n,a,e]

theorem split (hn : n = 5600) (g : Bound U ((5/16*tiny s))) (hl : s+2 ≤ 76)
    {X D : CMatrix d} (hx : matrixOpNorm X ≤ 1) (hd : matrixOpNorm D ≤ 1)
    (he : 16*cost U D ≤ 88000*(5/16*tiny s)^2) :
    4*(metric d).dot (X-heat U n X) D ≤
      730*length U n X*tiny s + 94000*tiny s^2 := by
  let W := heat U 2280 X
  have hp := (tiny_pos s).le
  have p : 16*(5/16*tiny s)^2 = 25/16*tiny s^2 := by
    ring
  have c₁ : 4*length U 2280 D ≤ 730*tiny s := by
    have t := Steep.capAt (n:=2280) g D hd 1140 (by decide)
    rw [Nat.cast_ofNat] at t
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [t,he,p,sq_nonneg (tiny s)]
  have c₂ : 4*length U 3320 D ≤ 780*tiny s := by
    have t := Steep.capAt (n:=3320) g D hd 1660 (by decide)
    rw [Nat.cast_ofNat] at t
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [t,he,p,sq_nonneg (tiny s)]
  have c₃ : length U 3320 W ≤ 120*tiny s := by
    have t := Steep.capAt (n:=3320) g W (heat_op _ _ hx) 1660 (by decide)
    rw [Nat.cast_ofNat] at t
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [t,settled (n:=2280) le_rfl g hl hx,p,sq_nonneg (tiny s)]
  have u := mul_le_mul (Flint.first_length U hn X) c₁
    (mul_nonneg (by norm_num) (length_pos _ _ _)) (length_pos _ _ _)
  have v := mul_le_mul c₃ c₂ (mul_nonneg (by norm_num) (length_pos _ _ _)) (by positivity)
  have w : heat U n X = heat U 3320 W := by
    rw [show n = 3320 + 2280 by omega,heat,pow_add,Module.End.mul_apply]
  rw [w,show X-heat U 3320 W = (X-W)+(W-heat U 3320 W) by abel,Form.add]
  linarith only [u,v,Heat.cs U 2280 X D,Heat.cs U 3320 W D,sq_nonneg (tiny s)]

#print axioms split
end MIPStar.Connes.Phase3Obstruction.Ember
