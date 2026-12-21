import Connes.Phase3Obstruction.FlintResult
import Connes.Phase3Obstruction.NorthPick

/-! Keep the two contributions to travel in a sum of squares.
The optimum for the resulting product on a circle is the
vertex of a concave quadratic in the squared step allowance. -/
namespace MIPStar.Connes.Phase3Obstruction.Zephyr
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

theorem quadratic {A B L h t κ c : ℝ} (hAB : B^2 < A^2)
    (hfit : A^4 * κ^2 ≤ 4*(A^2-B^2)*c^2) (hc : 0 ≤ c)
    (b : L^2 ≤ (A*h)^2 + (B*t)^2) :
    κ * L * t ≤ c*(h^2 + t^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  have hx : 0 < 4*(A^2-B^2) := by linarith only [hAB]
  apply (mul_le_mul_iff_right₀ hx).mp
  have a := mul_le_mul_of_nonneg_left b (show 0 ≤ 4*(A^2-B^2)*κ^2*t^2 by positivity)
  have e := mul_le_mul_of_nonneg_right hfit (sq_nonneg (h^2+t^2))
  linarith only [a,e,sq_nonneg (κ*(A^2*(h^2+t^2)-2*(A^2-B^2)*t^2))]

def main (initial : Bool) (e : ℕ) := (if initial then 51 else 36)*e
def drift (initial : Bool) (u : ℕ) := (if initial then 315000 else 212000)*u
def tail (initial : Bool) (u : ℕ) := (if initial then 2000000 else 67000000)*u^2

def pass (initial : Bool) (e u w : ℕ) :=
  let A := main initial e
  let B := drift initial u
  let T := tail initial u
  B^2 < A^2 ∧ T ≤ w^2 ∧ A^4*(1045*u)^2 ≤ 4*(A^2-B^2)*(w^2-T)^2

instance (initial : Bool) (e u w : ℕ) : Decidable (pass initial e u w) := by
  unfold pass
  infer_instance

theorem bound {initial : Bool} {e u w : ℕ} {L h t : ℝ}
    (g : pass initial e u w)
    (v : L^2 ≤ (↑(main initial e)*h)^2+(↑(drift initial u)*t)^2) :
    1045*L*(u*t) + ↑(tail initial u)*(h^2+t^2) ≤ (w:ℝ)^2*(h^2+t^2) := by
  obtain ⟨a,b,c⟩ := g
  have j : (↑(drift initial u):ℝ)^2 < (↑(main initial e):ℝ)^2 := by exact_mod_cast a
  have k : (↑(tail initial u):ℝ) ≤ (w:ℝ)^2 := by exact_mod_cast b
  have d : (↑(main initial e):ℝ)^4 * (1045*(u:ℝ))^2 ≤
      4*((↑(main initial e):ℝ)^2-(↑(drift initial u):ℝ)^2)*((w:ℝ)^2-↑(tail initial u))^2 := by
    have z := (Nat.cast_le (α:=ℝ)).mpr c
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow (w^2-tail initial u),
      Nat.cast_sub b,Nat.cast_sub a.le] at z
    push_cast at z
    exact z
  linarith only [quadratic j d (sub_nonneg.mpr k) v]

#print axioms bound
end MIPStar.Connes.Phase3Obstruction.Zephyr
