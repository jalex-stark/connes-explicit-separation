import Deprecated.Connes.Phase3Obstruction.SolarTravel

/-! Keep the two contributions to travel in a sum of squares.
The optimum for the resulting product on a circle is the
vertex of a concave quadratic in the squared step allowance. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

open Zephyr (quadratic)

def main (initial : Bool) (e : ℕ) := (if initial then 51 else 36)*e
def drift (initial : Bool) (u : ℕ) := (if initial then 66000 else 46300)*u
def tail (initial : Bool) (u : ℕ) := (if initial then 253000 else 1400000)*u^2

def pass (initial : Bool) (e u w : ℕ) :=
  let A := main initial e
  let B := drift initial u
  let T := tail initial u
  B^2 < A^2 ∧ T ≤ w^2 ∧ A^4*(260*u)^2 ≤ 4*(A^2-B^2)*(w^2-T)^2

instance (initial : Bool) (e u w : ℕ) : Decidable (pass initial e u w) := by
  unfold pass
  infer_instance

theorem bound {initial : Bool} {e u w : ℕ} {L h t : ℝ}
    (g : pass initial e u w)
    (v : L^2 ≤ (↑(main initial e)*h)^2+(↑(drift initial u)*t)^2) :
    260*L*(u*t) + ↑(tail initial u)*(h^2+t^2) ≤ (w:ℝ)^2*(h^2+t^2) := by
  obtain ⟨a,b,c⟩ := g
  have j : (↑(drift initial u):ℝ)^2 < (↑(main initial e):ℝ)^2 := by exact_mod_cast a
  have k : (↑(tail initial u):ℝ) ≤ (w:ℝ)^2 := by exact_mod_cast b
  have d : (↑(main initial e):ℝ)^4 * (260*(u:ℝ))^2 ≤
      4*((↑(main initial e):ℝ)^2-(↑(drift initial u):ℝ)^2)*((w:ℝ)^2-↑(tail initial u))^2 := by
    have z := (Nat.cast_le (α:=ℝ)).mpr c
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow (w^2-tail initial u),
      Nat.cast_sub b,Nat.cast_sub a.le] at z
    push_cast at z
    exact z
  linarith only [quadratic j d (sub_nonneg.mpr k) v]

#print axioms bound
end MIPStar.Connes.Phase3Obstruction.Solar
