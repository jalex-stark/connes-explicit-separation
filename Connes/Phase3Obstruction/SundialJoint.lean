import Connes.Phase3Obstruction.SundialTravel

/-! Bound the joint test by the actual length of a cycle.
Apply the four retention inequalities as in EmberTotal. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Heat Weighted Hinge Finset
open Comet (joint joint_op retain)
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
variable {d k u m : ℕ} [NeZero d] {B : Six d} {q δ : ℝ} {X Y Z : CMatrix d}

theorem jointMetric (a : Ray.Regular B δ) (hd : 1024*δ ≤ q)
    (gl : Steep.Bound B.powers (5/16*q)) (hy : matrixOpNorm Y ≤ 1)
    (e : cost B.powers Y ≤ 43*(5/16*q)^2) (hm : 25*(44*113000+75264*k) ≤ 256*m^2) :
    4*length B.powers (ticks k) (joint B Y) ≤ m*q := by
  have hp : 0 ≤ q := by linarith only [hd,a.oa.pos]
  have l := Steep.capAt gl _ (joint_op B hy) (56*k) (show ticks k = 56*k + 56*k by unfold ticks;omega)
  push_cast at l
  have b := joint_cost a.series a a.bridges hy (by linarith only [hd] : 320*δ ≤ 5/16*q) e
  apply le_of_sq_le_sq _ (by positivity)
  have w : (25:ℝ)*(44*113000+75264*k) ≤ 256*m^2 := by exact_mod_cast hm
  linarith only [b,l,mul_le_mul_of_nonneg_right w (sq_nonneg q)]

theorem jointTotal (a : Ray.Regular B δ) (hd : 1024*δ ≤ q)
    (gl : Steep.Bound B.powers (5/16*q)) (hx : matrixOpNorm X ≤ 1)
    (he : Real.sqrt (cost B.G X) ≤ u*q) (hn : 23*u^2 ≤ 19*2^(3*k))
    (hm : 25*(44*113000+75264*k) ≤ 256*m^2)
    (e : cost B.powers (B.channel (ticks k) X) ≤ 43*(5/16*q)^2) :
    let Z := B.half (ticks k) X
    let Y := B.channel (ticks k) X
    ∑ i : Fin 4, disp (B.G (Fin.natAdd 5 i)) Y ^ 2 ≤
      2*(128+m)*length B.powers (ticks k) Z*q + 4096*q^2 := by
  let Z := B.half (ticks k) X
  let Y := B.channel (ticks k) X
  let f (i : Fin 4) := B.G (Fin.natAdd 5 i)
  have hz : matrixOpNorm Z ≤ 1 := rotate_op _ (heat_op _ _ hx)
  have hy : matrixOpNorm Y ≤ 1 := heat_op _ _ hz
  have r (i : Fin 4) :
      disp (f i) Y ^ 2 ≤ (32*q)^2 + 2*(32*q)*length B.powers (ticks k) Z +
        2*(metric d).dot (Z-Y) (act (f i)⁻¹ Y) := by
    have t : disp (f i) Z ≤ 32*q := start a hd hx he hn i
    exact (retain (U:=B.powers) (n:=ticks k) (X:=Z) (f i)).trans (by
      change disp (f i) Z ^ 2 + 2*disp (f i) Z*length B.powers (ticks k) Z +
        2*(metric d).dot (Z-Y) (act (f i)⁻¹ Y) ≤ _
      linarith only [pow_le_pow_left₀ (disp_pos _ _) t 2,
        mul_le_mul_of_nonneg_right t (length_pos B.powers (ticks k) Z)])
  have c : 4*(metric d).dot (Z-Y) (joint B Y) ≤ length B.powers (ticks k) Z*(m*q) := by
    have t := Heat.cs B.powers (ticks k) Z (joint B Y)
    change (metric d).dot (Z-Y) _ ≤ _ at t
    linarith only [t,mul_le_mul_of_nonneg_left (jointMetric a hd gl hy e hm)
      (length_pos B.powers (ticks k) Z)]
  have eq : joint B Y = (1/4:ℝ) • ((act (f 0)⁻¹ Y + act (f 1)⁻¹ Y) +
      (act (f 2)⁻¹ Y + act (f 3)⁻¹ Y)) := rfl
  rw [eq,Form.scale',Form.add',Form.add',Form.add'] at c
  change (∑ i : Fin 4, disp (f i) Y ^ 2) ≤ _
  have p (F : Fin 4 → ℝ) : ∑ i, F i = F 0 + (F 1 + (F 2 + F 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [p]
  linarith only [c,r 0,r 1,r 2,r 3]

#print axioms jointTotal
end MIPStar.Connes.Phase3Obstruction.Sundial
