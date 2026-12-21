import Connes.AltStatement
import Deprecated.Connes.Round

/-! Declarations formerly in `Connes.AltStatement` that no main theorem uses. -/

/-! Alekseev–Liu–Thom, arXiv:2609.37761v2, intro:main-gap and main:internality.
The tracial matrix ultraproduct is described by bounded representatives and
equality modulo its 2-null ideal. We use a witness to the distance bound in the
commutant. This is equivalent to using the conditional expectation, the nearest
point. No convergence rate and no finite-coordinate spectral gap is required. -/
namespace MIPStar.ConnesALT

open Filter Topology Microstate ConnesRound Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ → ℕ} {F : Filter ℕ}

/-- Unitary lifting used in interpreting main:internality. The one-sided
unitarity defect alone suffices for square matrices. -/
theorem lift {x : Seq d} (hx : IsU F x) :
    ∃ u : (n : ℕ) → unitary (M (d n)), Null F (d := d) (fun n => x n - (u n).val) := by
  choose u hu using fun n => polar (x n)
  exact ⟨u, squeeze_zero (fun _ => q_pos _) (fun n => (hu n).second) hx.2.1⟩

/-- The zero ideal is closed under asymptotic addition. -/
theorem null_add {x y : Seq d} (hx : Null F x) (hy : Null F y) : Null F (x+y) := by
  have h := (Tendsto.add hx hy).const_mul (2 : ℝ)
  rw [zero_add, mul_zero] at h
  apply squeeze_zero (fun n => q_pos _) _ h
  intro n
  simpa only [Pi.add_apply, add_sub_cancel_right, sub_zero] using
    q_split (x n + y n) (y n) 0

/-- Adjoint invariance, needed for symmetrizing a tuple. -/
theorem null_adj {x : Seq d} (hx : Null F x) :
    Null F (d := d) (fun n => (x n)ᴴ) := by
  exact Tendsto.congr (fun n => (q_adj (x n)).symm) hx

/-- Equality of the two representatives implies membership in the same
internal algebra. This direction uses no spectral gap. -/
theorem inside_congr {x y : Seq d} (h : Null F (x-y))
    {A : (n : ℕ) → StarSubalgebra ℂ (M (d n))} (hy : Inside F A y) : Inside F A x := by
  obtain ⟨a, ha, hA, hay⟩ := hy
  refine ⟨a, ha, hA, ?_⟩
  simpa only [sub_add_sub_cancel] using null_add h hay

#print axioms lift
#print axioms null_add
#print axioms inside_congr

end
end MIPStar.ConnesALT
