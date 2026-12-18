module

public import Connes.Round

@[expose] public section
/-! Alekseev–Liu–Thom, arXiv:2609.37761v2, intro:main-gap and main:internality.
The tracial matrix ultraproduct is described by bounded representatives and
equality modulo its 2-null ideal. We use a witness to the distance bound in the
commutant. This is equivalent to using the conditional expectation, the nearest
point. No convergence rate and no finite-coordinate spectral gap is required. -/
namespace MIPStar.ConnesALT

open Filter Topology Microstate ConnesRound Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

/-- Matrices of a specified numeric size, including the scalar case. -/
abbrev M (d : ℕ) := Mat (Fin d)

/-- Representatives of elements of a product with variable dimensions. -/
abbrev Seq (d : ℕ → ℕ) := (n : ℕ) → M (d n)

/-- Uniform boundedness for the operator norm. -/
def Bdd {d : ℕ → ℕ} (x : Seq d) : Prop := ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C

/-- The normalized Hilbert–Schmidt null ideal on bounded sequences. -/
def Null (F : Filter ℕ) {d : ℕ → ℕ} (x : Seq d) : Prop :=
  Tendsto (fun n => q (x n)) F (𝓝 0)

/-- Unitarity of the quotient class. No unitarity of the lifts is presumed. -/
def IsU (F : Filter ℕ) {d : ℕ → ℕ} (x : Seq d) : Prop :=
  Bdd x ∧ Null F (d := d) (fun n => (x n)ᴴ * x n - 1) ∧
    Null F (d := d) (fun n => x n * (x n)ᴴ - 1)

/-- Additive commutator for the energy of the paper. -/
def bracket {d : ℕ} (u x : M d) := u * x - x * u

/-- Equation intro:main-gap, left hand side. The dimension is in q. -/
def energy {d h : ℕ} (u : Fin h → M d) (x : M d) : ℝ :=
  (∑ j, q (bracket (u j) x)) / (4 * h : ℝ)

/-- Membership in the relative commutant of the quotient tuple. -/
def Central (F : Filter ℕ) {d : ℕ → ℕ} {h : ℕ}
    (u : Fin h → Seq d) (x : Seq d) : Prop :=
  Bdd x ∧ ∀ j, Null F (d := d) (fun n => bracket (u j n) (x n))

/-- The inequality for every element holds in the ultralimit. Equivalently, for
each x at least one central c does as well as the required distance bound. -/
def Gap (F : Filter ℕ) {d : ℕ → ℕ} {h : ℕ}
    (u : Fin h → Seq d) (κ : ℝ) : Prop :=
  ∀ x : Seq d, Bdd x → ∃ c : Seq d, Central F u c ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F,
      κ * q (x n - c n) ≤ energy (fun j => u j n) (x n) + ε

/-- Internal membership in the coordinate algebras. We quantify over the possible
bounded lift. A subalgebra of a single finite matrix algebra is already closed. -/
def Inside (F : Filter ℕ) {d : ℕ → ℕ} (A : (n : ℕ) → StarSubalgebra ℂ (M (d n)))
    (x : Seq d) : Prop :=
  ∃ a : Seq d, Bdd a ∧ (∀ n, a n ∈ A n) ∧ Null F (x-a)

/-- ALT main:internality. These quantifiers include arbitrary bounded lifts of all
unitaries, each positive dimension sequence and each free ultrafilter on ℕ. -/
def Internality : Prop :=
  ∀ (d : ℕ → ℕ) [∀ n, NeZero (d n)] (ω : Ultrafilter ℕ), (ω : Filter ℕ) ≤ atTop →
    ∀ (h : ℕ) [NeZero h] (u : Fin h → Seq d), (∀ j, IsU ω (u j)) →
      ∀ κ : ℝ, 0 < κ → κ < 1 → Gap ω u κ →
        ∃ A : (n : ℕ) → StarSubalgebra ℂ (M (d n)),
          ∀ x : Seq d, Bdd x → (Central ω u x ↔ Inside ω A x)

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

#print axioms Internality
#print axioms lift
#print axioms null_add
#print axioms inside_congr

end
end MIPStar.ConnesALT
