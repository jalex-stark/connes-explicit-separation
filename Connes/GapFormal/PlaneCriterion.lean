import Connes.GapFormal.PlaneCount

/-! costprofile.tex, eq:asym. The two dimension comparisons force both degrees to vanish. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


/-- Numerical margins needed for the two dimension comparisons (eq:asym). -/
structure Margin (q a b d : ℕ) : Prop where
  short : 2*a+d < q
  tall : b+d < q
  det : d*(a+d) < (q-(2*a+d))*(q-(b+d))

/-- The asymmetric inequalities force both effective dimensions to vanish (eq:asym). -/
lemma vanish {q : ℕ} (h : Margin q a b d) (i : n ≤ a)
    (x : n*q ≤ n*b+n*m+d*(n+m)) (y : m*q ≤ m*a + m*n + d*(m+n)) :
    n = 0 ∧ m = 0 := by
  let u := q-(2*a+d)
  let v := q-(b+d)
  have t : 0 < u := Nat.sub_pos_of_lt h.short
  have k : u+(2*a+d) = q := Nat.sub_add_cancel h.short.le
  have l : v+(b+d) = q := Nat.sub_add_cancel h.tall.le
  have f : n*v ≤ m*(a+d) := by
    linarith only [x,congrArg (fun z => n*z) l,Nat.mul_le_mul_right m i]
  have g : m*u ≤ d*n := by
    linarith only [y,congrArg (fun z => m*z) k,Nat.mul_le_mul_left m i]
  have e : n = 0 := by
    by_contra! p
    have z : n*(d*(a+d)) < n*(u*v) := Nat.mul_lt_mul_of_pos_left h.det (by omega)
    linarith only [z,Nat.mul_le_mul_right u f,Nat.mul_le_mul_right (a+d) g]
  rw [e,mul_zero,nonpos_iff_eq_zero,mul_eq_zero] at g
  exact ⟨e,g.resolve_right t.ne'⟩

#print axioms vanish
end MIPStar.GapFormal.ScalePrice.Plane
