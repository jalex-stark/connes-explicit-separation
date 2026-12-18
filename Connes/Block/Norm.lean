module

public import Connes.Block.Statement
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Unitary.Span

@[expose] public section
/-! Normalized real trace geometry for NORMALIZATION.md §6.
We use the real Hilbert space of *all* complex matrices. The ambient matrices retain
their operator norm throughout, while the synonym below carries the normalized 2-norm. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

/-- A unital star subalgebra of the ambient matrices. -/
abbrev Alg (d : ℕ) := StarSubalgebra ℂ (M d)

/-- Real normalized trace pairing. -/
def ip (x y : M d) : ℝ := tr (xᴴ * y)

theorem ip_comm (x y : M d) : ip x y = ip y x := by
  rw [ip, ip, ← tr_adj (xᴴ * y), conjTranspose_mul, conjTranspose_conjTranspose]

theorem ip_self (x : M d) : ip x x = q x := rfl

theorem ip_add (x y z : M d) : ip x (y+z) = ip x y + ip x z := by
  rw [ip, mul_add, tr_add]; rfl

theorem ip_sub (x y z : M d) : ip x (y-z) = ip x y - ip x z := by
  rw [ip, mul_sub, tr_sub]; rfl

theorem ip_sum {α : Type} [Fintype α] (x : M d) (y : α → M d) :
    ip x (∑ i, y i) = ∑ i, ip x (y i) := by
  rw [ip, Finset.mul_sum, tr_sum]; rfl

theorem ip_smul (x y : M d) (t : ℝ) : ip x (t • y) = t * ip x y := by
  rw [ip, mul_smul_comm, tr_smul]; rfl

theorem ip_left (x y z : M d) : ip (x * y) z = ip y (xᴴ * z) := by
  rw [ip, ip, conjTranspose_mul, Matrix.mul_assoc]

theorem ip_right (x y z : M d) : ip (x * y) z = ip x (z * yᴴ) := by
  rw [ip, ip, conjTranspose_mul, Matrix.mul_assoc, rotate yᴴ, Matrix.mul_assoc]

theorem ip_both_adj (x y : M d) : ip xᴴ yᴴ = ip x y := by
  rw [ip, conjTranspose_conjTranspose, rotate, ← ip, ip_comm]

theorem ip_mul_left (x y z : M d) : ip x (y * z) = ip (yᴴ * x) z := by
  rw [ip_left, conjTranspose_conjTranspose]

theorem ip_mul_right (x y z : M d) : ip x (y * z) = ip (x * zᴴ) y := by
  rw [ip_right, conjTranspose_conjTranspose]

theorem ip_smul_left (x y : M d) (t : ℝ) : ip (t • x) y = t * ip x y := by
  rw [ip_comm, ip_smul, ip_comm y]

theorem q_smul (x : M d) (t : ℝ) : q (t • x) = t^2 * q x := by
  rw [← ip_self, ip_smul_left, ip_smul, ip_self, sq, mul_assoc]

theorem q_zero : q (0 : M d) = 0 := by rw [q, mul_zero, tr_zero]

theorem q_eq_zero [NeZero d] (x : M d) : q x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : (Fintype.card (Fin d) : ℝ) ≠ 0 := by
      rw [Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (NeZero.ne d)
    have h1 : (xᴴ * x).trace.re = 0 := (div_eq_zero_iff.mp h).resolve_right h0
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [← QInfo.PosSemidef.ofReal_trace_re (posSemidef_conjTranspose_mul_self x), h1,
      Complex.ofReal_zero]
  · rintro rfl
    exact q_zero

theorem hmul {x y : M d} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ hx (norm_nonneg _) hy)

theorem hadj {x : M d} (hx : ‖x‖ ≤ 1) : ‖xᴴ‖ ≤ 1 := by
  rwa [← star_eq_conjTranspose, norm_star]

theorem unit_norm {u : M d} (hu : u ∈ unitary (M d)) : ‖u‖ ≤ 1 :=
  QInfo.norm_le_one_of_mem_unitary hu

/-- The bundled C-star structure uses the ambient L2 operator norm. -/
def operator (d : ℕ) : CStarAlgebra (M d) where

theorem gram_le {x : M d} (hx : ‖x‖ ≤ 1) : xᴴ * x ≤ 1 := by
  letI := operator d
  have h : 0 ≤ xᴴ*x := (posSemidef_conjTranspose_mul_self x).nonneg
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ h]
  exact hmul (hadj hx) hx

theorem q_mul_left {x : M d} (hx : ‖x‖ ≤ 1) (y : M d) : q (x * y) ≤ q y := by
  have h := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (gram_le hx))
  have t := tr_pos (h.conjTranspose_mul_mul_same y)
  simp only [mul_sub, sub_mul, Matrix.mul_one, tr_sub, Matrix.mul_assoc] at t
  simp only [q, conjTranspose_mul, Matrix.mul_assoc]
  exact sub_nonneg.mp t

theorem q_mul_right (x : M d) {y : M d} (hy : ‖y‖ ≤ 1) : q (x * y) ≤ q x := by
  rw [← q_adj, conjTranspose_mul]
  exact (q_mul_left (hadj hy) _).trans_eq (q_adj x)

theorem q_unit_left {u : M d} (hu : u ∈ unitary (M d)) (x : M d) : q (u*x) = q x :=
  q_left ⟨u,hu⟩ x

theorem q_unit_right {u : M d} (hu : u ∈ unitary (M d)) (x : M d) : q (x*u) = q x :=
  q_right ⟨u,hu⟩ x

theorem unit_adj {u : M d} (hu : u ∈ unitary (M d)) : uᴴ ∈ unitary (M d) :=
  Unitary.star_mem hu

theorem unit_L {u : M d} (hu : u ∈ unitary (M d)) : uᴴ * u = 1 := hu.1

theorem unit_R {u : M d} (hu : u ∈ unitary (M d)) : u * uᴴ = 1 := hu.2

theorem q_unit [NeZero d] {u : M d} (hu : u ∈ unitary (M d)) : q u = 1 := by
  rw [q, unit_L hu, tr_one]

theorem mem_adj {A : Alg d} {x : M d} (hx : x ∈ A) : xᴴ ∈ A := A.star_mem' hx

theorem mem_smul {A : Alg d} {x : M d} (hx : x ∈ A) (r : ℝ) : r • x ∈ A := by
  rw [← Complex.coe_smul]
  exact A.smul_mem hx _

/-- Real trace Hilbert space. This type synonym keeps the operator norm unambiguous. -/
def HS (d : ℕ) := M d

instance : AddCommGroup (HS d) := inferInstanceAs (AddCommGroup (M d))
instance : Module ℝ (HS d) := inferInstanceAs (Module ℝ (M d))

/-- The matrix-to-vector identification is the identity on entries. -/
def vec (d : ℕ) : M d ≃ₗ[ℝ] HS d := LinearEquiv.refl ℝ _

instance : FiniteDimensional ℝ (HS d) :=
  FiniteDimensional.of_injective (vec d).symm.toLinearMap (vec d).symm.injective

variable [NeZero d]

/-- The normalized real trace pairing is positive definite. -/
@[reducible] def hsCore (d : ℕ) [NeZero d] : InnerProductSpace.Core ℝ (HS d) where
  inner x y := ip ((vec d).symm x) ((vec d).symm y)
  conj_inner_symm x y := ip_comm _ _
  re_inner_nonneg x := q_pos _
  add_left x y z := by
    rw [map_add, ip_comm, ip_add, ip_comm _ ((vec d).symm x), ip_comm _ ((vec d).symm y)]
  smul_left x y c := by
    rw [map_smul, ip_smul_left]; rfl
  definite x hx := by
    apply (vec d).symm.injective
    exact (q_eq_zero _).mp hx

instance : NormedAddCommGroup (HS d) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := hsCore d)

instance : InnerProductSpace ℝ (HS d) :=
  letI := hsCore d
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (HS d))

theorem vec_inner (x y : M d) : inner ℝ (vec d x) (vec d y) = ip x y := rfl

/-- The normalized 2-norm of a matrix. -/
def hs (x : M d) := Real.sqrt (q x)

theorem vec_norm (x : M d) : ‖vec d x‖ = hs x := rfl

omit [NeZero d] in
theorem hs_nonneg (x : M d) : 0 ≤ hs x := Real.sqrt_nonneg _

omit [NeZero d] in
theorem hs_sq (x : M d) : hs x ^ 2 = q x := Real.sq_sqrt (q_pos _)

omit [NeZero d] in
theorem hs_le_iff {x : M d} {t : ℝ} (ht : 0 ≤ t) :
    hs x ≤ t ↔ q x ≤ t ^ 2 := by
  rw [← hs_sq, sq_le_sq₀ (hs_nonneg _) ht]

theorem hs_triangle (x y z : M d) : hs (x-z) ≤ hs (x-y) + hs (y-z) := by
  rw [← vec_norm, ← vec_norm, ← vec_norm, map_sub, map_sub, map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem q_triangle {x y z : M d} {r s : ℝ} (hr : 0 ≤ r) (hs' : 0 ≤ s)
    (h : q (x-y) ≤ r^2) (k : q (y-z) ≤ s^2) : q (x-z) ≤ (r+s)^2 :=
  (hs_le_iff (add_nonneg hr hs')).mp ((hs_triangle x y z).trans
    (add_le_add ((hs_le_iff hr).mpr h) ((hs_le_iff hs').mpr k)))

theorem continuous_q : Continuous (q (I := Fin d)) := by
  have hv : Continuous (vec d) := (vec d).toLinearMap.continuous_of_finiteDimensional
  have e : q (I := Fin d) = fun x => ‖vec d x‖ ^ 2 := by
    funext x
    rw [vec_norm, hs_sq]
  rw [e]
  exact hv.norm.pow 2

#print axioms q_mul_left
#print axioms q_triangle

end
end MIPStar.Connes.Block
