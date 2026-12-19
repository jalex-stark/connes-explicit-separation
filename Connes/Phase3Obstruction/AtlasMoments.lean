import Connes.Phase3Obstruction.AtlasAverage

/-! Integrate both quadratic costs with the exact moments of Fin 19.
Only the five coefficients of the two polynomials depend on the
generator profile. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open AltPort Crown Crown.Grid Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def first (x y z : ℝ) := 111*x+9*y+z
def second (x y z : ℝ) :=
  22755*x^2+1539*(2*x*y)+111*(2*x*z+y^2)+9*(2*y*z)+z^2

theorem moments (x y z : ℝ) :
    avg (fun j : F => x*(j.val:ℝ)^2+y*j.val+z) = first x y z ∧
    avg (fun j : F => (x*(j.val:ℝ)^2+y*j.val+z)^2) = second x y z := by
  have a : ∑ i : F, (i.val:ℝ) = 171 := by norm_cast
  have b : ∑ i : F, (i.val:ℝ)^2 = 2109 := by norm_cast
  have c : ∑ i : F, (i.val:ℝ)^3 = 29241 := by norm_cast
  have d : ∑ i : F, (i.val:ℝ)^4 = 432345 := by norm_cast
  have e (i : F) : (x*(i.val:ℝ)^2+y*i.val+z)^2 =
      x^2*(i.val:ℝ)^4+(2*x*y)*(i.val:ℝ)^3+(2*x*z+y^2)*(i.val:ℝ)^2+
      (2*y*z)*i.val+z^2 := by ring
  simp only [Crown.Grid.avg_eq,e,sum_add_distrib,←mul_sum,a,b,c,d,
    sum_const,card_univ,show Fintype.card F=19 by decide,nsmul_eq_mul,first,second]
  constructor <;> push_cast <;> ring

def mean (A B C E T R L : ℝ) :=
  30*second A B C + (2*T*(90/19))*first A B C + T^2 + 120*second 0 E R +
    (30*L^2+2*L*T*(90/19)+T^2)

def charge (a b v h o μ δ : ℝ) :=
  let p := bend b h
  let q := step a v h
  let r := p/2+2*q/19
  mean (-r) (19*r+2*o/19) (18*a+180*h+40*v+o) (p+2*q/19)
    (toll v o μ δ) (-9*p-q-2*o/19) (axis b v h o)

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
