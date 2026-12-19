import Connes.Phase3Obstruction.NorthVariance

/-! Integrate the remaining quadratic coefficients with the exact moments in AtlasMoments. -/
namespace MIPStar.Connes.Phase3Obstruction.North
open AltPort Crown Crown.Grid Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

open Atlas (first second moments)
open Compass (axis step roll slide bend slope)

def mean (A B C E T R L : ℝ) :=
  30*second A B C + (2*T*(90/19))*first A B C + T^2 + 240*second 0 E R +
    (30*L^2+2*L*T*(90/19)+T^2)

def charge (a b v h o μ δ : ℝ) :=
  let p := bend b h
  let q := step v h
  let r := p/2+2*q/19
  (30*(60*a^2+30*b^2)+120*b*fee μ δ*(90/19)+360*fee μ δ^2) + mean (-r) (19*r+2*o/19) (9*a+180*h+40*v+o) (p+2*q/19)
    (toll v o μ δ) (-9*p-q-2*o/19) (axis b v h o)

def value (a b v h o μ δ : ℝ) (j : F) :=
  let l := roll a b v h o j
  let z := axis b v h o
  let t := toll v o μ δ
  (30*(60*a^2+30*b^2)+120*b*fee μ δ*(90/19)+360*fee μ δ^2) + (30*l^2 + 2*t*(90/19)*l + t^2 + 240*slope b v h o j^2 +
    (30*z^2+2*z*t*(90/19)+t^2))

theorem exactMean (a b v h o μ δ : ℝ) : avg (fun i => value a b v h o μ δ i) = charge a b v h o μ δ := by
  let p := bend b h
  let q := step v h
  let r := p/2+2*q/19
  have f (j : F) : roll a b v h o j =
      (-r)*(j.val:ℝ)^2+(19*r+2*o/19)*j.val+(9*a+180*h+40*v+o) := by
    unfold roll slide r p q
    ring
  have g (j : F) : slope b v h o j =
      0*(j.val:ℝ)^2+(p+2*q/19)*j.val+(-9*p-q-2*o/19) := by
    unfold Compass.slope p q
    ring
  simp only [value,f,g]
  rw [avg_add,avg_const,avg_add,avg_add,avg_add,avg_add,avg_mul,avg_mul,avg_mul,avg_const,avg_const,
    (moments _ _ _).2,(moments _ _ _).1,(moments _ _ _).2]
  rfl

#print axioms exactMean
end
end MIPStar.Connes.Phase3Obstruction.North
