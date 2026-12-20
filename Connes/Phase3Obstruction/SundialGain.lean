import Connes.Phase3Obstruction.SundialJoint
import Connes.Phase3Obstruction.Quad

/-! Decay with variable travel and cooling charges. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Heat Weighted Hinge Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
variable {d k u m v g : ℕ} [NeZero d] {B : Six d} {q δ : ℝ} {X : CMatrix d}

def Rates (k u m g : ℕ) : Prop :=
  k ≤ 46 ∧ 23*u^2 ≤ 19*2^(3*k) ∧ 2000000000*(u^2+1) ≤ 2^(7*k)*9/10 ∧
    25*(44*113000+75264*k) ≤ 256*m^2 ∧ m+128 ≤ 18*g

instance (k u m g : ℕ) : Decidable (Rates k u m g) := by unfold Rates;infer_instance

theorem gain (a : Ray.Regular B δ) (hd : 1024*δ ≤ q)
    (gl : Steep.Bound B.powers (5/16*q)) (hx : matrixOpNorm X ≤ 1)
    (he : Real.sqrt (cost B.G X) ≤ u*q) (h : Rates k u m g) :
    cost B.powers (B.channel (ticks k) X) ≤ 43*(5/16*q)^2 ∧
    cost B.G (B.channel (ticks k) X) ≤ g*length B.powers (ticks k) (B.half (ticks k) X)*q+120*q^2 := by
  obtain ⟨hk,hn,hl,hm,hg⟩ := h
  have hp : 0 ≤ q := by linarith only [hd,a.oa.pos]
  let Y := B.channel (ticks k) X
  have e : cost B.powers Y ≤ 43*(5/16*q)^2 := by
    rw [show Y = B.channel (ticks k) X from rfl,Six.channel_eq]
    exact settled gl (rotate_op _ (heat_op _ _ hx)) (midpoint a hd hk hx he) hl
  refine ⟨e,?_⟩
  have t := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  simp only [first,Nat.cast_ofNat] at t
  have b := quadLamps a.series.eq Y
  unfold totalFive at b
  have p := jointTotal a hd gl hx he hn hm e
  dsimp only at p
  have r : (m:ℝ)+128 ≤ 18*g := by exact_mod_cast hg
  dsimp only [Y] at t b e
  linarith only [t,b,e,p,sq_nonneg q,mul_le_mul_of_nonneg_right r
      (mul_nonneg (length_pos B.powers (ticks k) (B.half (ticks k) X)) hp)]

theorem step (a : Ray.Regular B δ) (hd : 1024*δ ≤ q)
    (gl : Steep.Bound B.powers (5/16*q)) (hx : matrixOpNorm X ≤ 1)
    (he : Real.sqrt (cost B.G X) ≤ u*q) (cold : Bool)
    (warm : cold = true ∨ cost B.powers X ≤ 43*(5/16*q)^2) (h : Rates k u m g)
    (hv : g*((if cold then 137 else 37)*u+900)+120 ≤ v^2) :
    matrixOpNorm (B.channel (ticks k) X) ≤ 1 ∧
    Real.sqrt (cost B.G (B.channel (ticks k) X)) ≤ v*q ∧
    cost B.powers (B.channel (ticks k) X) ≤ 43*(5/16*q)^2 := by
  have hp : 0 ≤ q := by linarith only [hd,a.oa.pos]
  obtain ⟨e,c⟩ := gain a hd gl hx he h
  refine ⟨heat_op _ _ (rotate_op _ (heat_op _ _ hx)),Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩,e⟩
  have b := travel a hd gl h.1 hx cold warm
  have s := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ (if cold then 137 else 37) by split <;> norm_num)
  have w : (g:ℝ)*((if cold then 137 else 37)*u+900)+120 ≤ (v:ℝ)^2 := by
    cases cold <;> exact_mod_cast hv
  have f := mul_le_mul_of_nonneg_left (b.trans (add_le_add_left s _))
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) g) hp)
  linarith only [f,c,mul_le_mul_of_nonneg_right w (sq_nonneg q)]

#print axioms step
end MIPStar.Connes.Phase3Obstruction.Sundial
