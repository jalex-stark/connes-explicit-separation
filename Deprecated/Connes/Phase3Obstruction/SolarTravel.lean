import Deprecated.Connes.Phase3Obstruction.SolarGain
import Deprecated.Connes.Phase3Obstruction.SolarReserve

/-! Adapt PrismEnergy and PrismTravel to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar.Energy
open Prism (sites central)
open AltPort Crown Weighted Heat Hinge Accel Finset ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 730000
set_option maxRecDepth 16000
variable {d n : ℕ} {B : Base d} {X : CMatrix d} {q : ℝ}

variable [NeZero d]

theorem startPrice (hp : 0 ≤ X) (h : Paid.first B n X ≤ q^2) :
    shearPrice B X ≤ 576*q^2 := by
  have w := (Paid.lanes (Paid.readFirst hp h).1).1
  have z := single_le_sum (s:=univ) (f:=fun t : Fin (n+1) => evaluate (shearPrice B) (heat B.shears t.val X))
    (fun t _ => shearPositive B ((sound_heat B.shears t.val).pos hp)) (mem_univ 0)
  have y := z.trans w
  dsimp only at y
  rw [show heat B.shears ((0:Fin (n+1)).val) X = X from track_zero B n X,evaluate] at y
  linarith only [y,sq_nonneg q]

theorem shears (hp : 0 ≤ X) (hu : X ≤ 1) (h : Paid.first B n X ≤ q^2) :
    24*cost B.shears X ≤ 838/100*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) +
      294000000*q^2 := by
  have l := cost_sum B.shears X
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,Nat.cast_ofNat] at l
  change disp B.t X ^ 2 + (disp (ck B.t B.u) X ^ 2 + (disp (ck B.u B.v) X ^ 2 +
    (disp B.u X ^ 2 + (disp B.v X ^ 2 + disp (ck B.v B.t) X ^ 2)))) =
      4 * 6 * cost B.shears X at l
  obtain ⟨a,b,c,e,f,g⟩ := sites hp hu (startPrice hp h)
  unfold Base.p at a b
  unfold Base.q at c e
  linarith only [l,a,b,c,e,f,g,central B.t B.u X,central B.u B.v X,central B.v B.t X,sq_nonneg q]

end MIPStar.Connes.Phase3Obstruction.Solar.Energy

namespace MIPStar.Connes.Phase3Obstruction.Solar.Energy
open Prism (energy pos)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 780000
set_option maxRecDepth 15000
variable {d n : ℕ} [NeZero d] {B : Base d} {X Z : CMatrix d} {q : ℝ}

section
variable (c : Day.Metered B n q Z)
variable (h₀ : Paid.first B n Z ≤ q^2)
include c h₀

theorem pair :
    length B.powers n Z ^ 2 + length B.shears n Z ^ 2 + disp B.r Z ^ 2/2 ≤
      1296 * energy B Z + 2173000000*q^2 := by
  have h : act (1 : UnitaryMatrix d) Z = Z := by
    change (1:CMatrix d)*Z*star (1:CMatrix d) = Z
    simp
  have z := c.active.powers c.hp c.hu none
  change cost B.powers (act 1 Z) ≤ 96/100*totalFive B.H (act 1 Z) + 22000*(3*q)^2 at z
  rw [h,total_eq] at z
  unfold energy
  linarith only [z,c.lamp.travel,c.root.travel,B.split_cost Z,shears c.hp c.hu h₀,cost_pos B.shears Z,
    cost_pos B.H Z,sq_nonneg (disp B.r Z),sq_nonneg (disp B.t Z),sq_nonneg (disp B.u Z),sq_nonneg (disp B.v Z),sq_nonneg q]

theorem movement :
    hsNorm (Z - Weighted.block B n Z) ≤ 36*Real.sqrt (energy B Z) + 46700*q := by
  have p := c.pos
  have a := distanceHeat B.powers n Z (mid B n Z)
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  rw [Weighted.block,Module.End.mul_apply]
  linarith only [a,Day.GainInputs.midpoint (B:=B) (n:=n) (Z:=Z),pair c h₀,sq_nonneg q,pos B Z,
    Real.sq_sqrt (pos B Z),mul_nonneg (Real.sqrt_nonneg (energy B Z)) p]

end
end MIPStar.Connes.Phase3Obstruction.Solar.Energy
