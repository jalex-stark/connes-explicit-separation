import Connes.Phase3Obstruction.AtlasMoments
import Deprecated.Connes.Phase3Obstruction.AtlasAverage

/-! Declarations formerly in `Connes.Phase3Obstruction.AtlasMoments` that no main theorem uses. -/

/-! Integrate both quadratic costs with the exact moments of Fin 19.
Only the five coefficients of the two polynomials depend on the
generator profile. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open AltPort Crown Crown.Grid Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def value (a b v h o μ δ : ℝ) (j : F) :=
  let l := roll a b v h o j
  let z := axis b v h o
  let t := toll v o μ δ
  30*l^2 + 2*t*(90/19)*l + t^2 + 120*slope a b v h o j^2 +
    (30*z^2+2*z*t*(90/19)+t^2)

theorem exactMean (a b v h o μ δ : ℝ) : avg (fun i => value a b v h o μ δ i) = charge a b v h o μ δ := by
  let p := bend b h
  let q := step a v h
  let r := p/2+2*q/19
  have f (j : F) : roll a b v h o j =
      (-r)*(j.val:ℝ)^2+(19*r+2*o/19)*j.val+(18*a+180*h+40*v+o) := by
    unfold roll slide r p q
    ring
  have g (j : F) : slope a b v h o j =
      0*(j.val:ℝ)^2+(p+2*q/19)*j.val+(-9*p-q-2*o/19) := by
    unfold slope p q
    ring
  simp only [value,f,g]
  rw [avg_add,avg_add,avg_add,avg_add,avg_mul,avg_mul,avg_mul,avg_const,avg_const,
    (moments _ _ _).2,(moments _ _ _).1,(moments _ _ _).2]
  rfl

#print axioms exactMean
end
end MIPStar.Connes.Phase3Obstruction.Atlas
