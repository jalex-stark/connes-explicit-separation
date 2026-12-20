import Connes.Phase3Obstruction.DawnVariance

/-! Integrate the two centered contributions and the quadratic slide.
The joint variance estimate treats j outside the average over k. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Slide
open AltPort Crown Crown.Grid Finset Hinge
open Atlas (first second moments)
open Compass (advance)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

def mean (A B C E T R : ℝ) :=
  30*second A B C + (2*T*(90/19))*first A B C + T^2 + 225/2*second 0 E R

def charge (a b v h o μ δ : ℝ) :=
  let p := bend b v h
  let q := step v
  let r := p/2+2*q/19
  mean (-r) (19*r+2*o/19) (9*a+72*h+80*v+o) (p+2*q/19)
    (toll v o μ δ) (-10*p-q-2*o/19) + 5*a^2*(30*(90/19))

def value (a b v h o μ δ : ℝ) (j : F) :=
  let l := roll a b v h o j
  let t := toll v o μ δ
  30*l^2 + 2*t*(90/19)*l + t^2 + 225/2*slope b v h o j^2

theorem exactMean (a b v h o μ δ : ℝ) :
    avg (fun i => value a b v h o μ δ i) + 5*a^2*(30*(90/19)) = charge a b v h o μ δ := by
  let p := bend b v h
  let q := step v
  let r := p/2+2*q/19
  have f (j : F) : roll a b v h o j =
      (-r)*(j.val:ℝ)^2+(19*r+2*o/19)*j.val+(9*a+72*h+80*v+o) := by
    unfold roll slide r p q
    ring
  have g (j : F) : slope b v h o j =
      0*(j.val:ℝ)^2+(p+2*q/19)*j.val+(-10*p-q-2*o/19) := by
    unfold slope p q
    ring
  simp only [value,f,g]
  rw [avg_add,avg_add,avg_add,avg_mul,avg_mul,avg_mul,avg_const,
    (moments _ _ _).2,(moments _ _ _).1,(moments _ _ _).2]
  rfl

theorem fullMean (a b v h o μ δ : ℝ) :
    avg (fun j => avg (fun k => avg (fun n => fee a b v h o μ δ n j k ^ 2))) ≤
      charge a b v h o μ δ := by
  let q (n j : F) := avg fun k => advance n j k^2
  have z : avg (fun j => avg (fun n => q n j)) = 30*(90/19) := by
    rw [avg_comm]
    unfold q
    simp only [square,avg_mul,arcMean]
  have m (j : F) :
      avg (fun k => avg (fun n => fee a b v h o μ δ n j k ^ 2)) ≤
        value a b v h o μ δ j+5*a^2*avg (fun n => q n j) := by
    rw [avg_comm]
    apply (avg_mono (fun n => costMean n j)).trans_eq
    rw [avg_add,avg_add,Oriented.arcSq,avg_const,avg_mul]
    unfold value q
    ring
  apply (avg_mono m).trans_eq
  rw [avg_add,avg_mul,z,exactMean]

#print axioms fullMean
end
end MIPStar.Connes.Phase3Obstruction.Dawn.Slide
