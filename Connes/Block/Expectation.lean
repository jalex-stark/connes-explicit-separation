module

public import Connes.Block.Norm
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

@[expose] public section
/-! The real trace projection and its two contraction properties, NORMALIZATION.md §6.1.
The negative-part proof uses the same test as the GYZ supplement
(ThomGame/Analysis/MatrixConditionalExpectation.lean), over the real trace pairing. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} (A : Alg d)

theorem alg_closed : IsClosed (A : Set (M d)) :=
  A.toSubalgebra.toSubmodule.closed_of_finiteDimensional

theorem functional_mem {x : M d} (hx : x ∈ A) (h : IsSelfAdjoint x) (f : ℝ → ℝ) :
    cfc f x ∈ A := by
  letI := operator d
  rw [cfc_real_eq_complex f h]
  exact StarAlgebra.elemental.le_of_mem (alg_closed A) hx (cfc_apply_mem_elemental _ _)

theorem root_mem {x : M d} (hx : x ∈ A) (h : 0 ≤ x) : CFC.sqrt x ∈ A := by
  rw [CFC.sqrt_eq_real_sqrt _ h, cfcₙ_eq_cfc]
  exact functional_mem A hx h.isSelfAdjoint _

/-- Real trace subspace of a matrix algebra. -/
def subspace : Submodule ℝ (HS d) :=
  (A.toSubalgebra.toSubmodule.restrictScalars ℝ).comap (vec d).symm.toLinearMap

variable [NeZero d]

local instance hasProj : (subspace A).HasOrthogonalProjection := by
  letI : CompleteSpace (subspace A) := FiniteDimensional.complete ℝ _
  infer_instance

/-- Trace-preserving conditional expectation. -/
def E : M d →ₗ[ℝ] M d :=
  (vec d).symm.toLinearMap.comp
    ((subspace A).starProjection.toLinearMap.comp (vec d).toLinearMap)

theorem E_mem (x : M d) : E A x ∈ A :=
  (subspace A).starProjection_apply_mem (vec d x)

theorem E_pair {a : M d} (ha : a ∈ A) (x : M d) : ip a (E A x) = ip a x := by
  have h : inner ℝ (vec d a)
      (vec d x - (subspace A).starProjection (vec d x)) = 0 :=
    (subspace A).sub_starProjection_mem_orthogonal (vec d x) (vec d a) ha
  rw [inner_sub_right] at h
  exact (sub_eq_zero.mp h).symm

theorem E_unique {x b : M d} (hb : b ∈ A)
    (h : ∀ a ∈ A, ip a x = ip a b) : E A x = b := by
  apply sub_eq_zero.mp
  apply (q_eq_zero _).mp
  have hu := A.sub_mem (E_mem A x) hb
  rw [← ip_self, ip_sub, E_pair A hu, h _ hu, sub_self]

theorem E_fix {x : M d} (hx : x ∈ A) : E A x = x :=
  E_unique A hx fun _ _ => rfl

theorem E_one : E A 1 = 1 := E_fix A A.one_mem

theorem E_left {a : M d} (ha : a ∈ A) (x : M d) : E A (a*x) = a * E A x := by
  apply E_unique A (A.mul_mem ha (E_mem A _))
  intro b hb
  rw [ip_mul_left, ip_mul_left b a, E_pair A (A.mul_mem (mem_adj ha) hb)]

theorem E_right (x : M d) {a : M d} (ha : a ∈ A) : E A (x*a) = E A x * a := by
  apply E_unique A (A.mul_mem (E_mem A _) ha)
  intro b hb
  rw [ip_mul_right, ip_mul_right b _ a, E_pair A (A.mul_mem hb (mem_adj ha))]

theorem E_adj (x : M d) : E A xᴴ = (E A x)ᴴ := by
  apply E_unique A (mem_adj (E_mem A _))
  intro a ha
  rw [← ip_both_adj a, ← ip_both_adj a (E A x)ᴴ, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, E_pair A (mem_adj ha)]

theorem E_symm (x y : M d) : ip (E A x) y = ip x (E A y) := by
  rw [← E_pair A (E_mem A x), ip_comm, E_pair A (E_mem A y), ip_comm]

theorem E_pyth (x : M d) : q (x - E A x) = q x - q (E A x) := by
  have h : ip x (E A x) = q (E A x) := by
    rw [ip_comm, ← E_pair A (E_mem A x), ip_self]
  rw [q_expand, ← ip, h]
  ring

theorem E_q (x : M d) : q (E A x) ≤ q x :=
  sub_nonneg.mp ((E_pyth A x) ▸ q_pos (x - E A x))

theorem E_best {b : M d} (hb : b ∈ A) (x : M d) : q (x - E A x) ≤ q (x-b) := by
  have h := q_pos ((E A x) - b)
  rw [q_expand, ← ip, ip_comm, E_pair A hb, ip_comm] at h
  rw [E_pyth, q_expand, ← ip]
  linarith

theorem E_pos {x : M d} (hx : 0 ≤ x) : 0 ≤ E A x := by
  let y := E A x
  have hy : IsSelfAdjoint y := by
    change (E A x)ᴴ = E A x
    rw [← E_adj, ← star_eq_conjTranspose, hx.isSelfAdjoint.star_eq]
  have hm : y⁻ ∈ A := by
    rw [CFC.negPart_def, cfcₙ_eq_cfc]
    exact functional_mem A (E_mem A x) hy _
  have hn : (y⁻)ᴴ = y⁻ := (CFC.negPart_nonneg y).isSelfAdjoint.star_eq
  have hp := prod_pos (CFC.negPart_nonneg y).posSemidef hx.posSemidef
  have h : ip y⁻ y = ip y⁻ x := E_pair A hm x
  rw [ip, ip, hn] at h
  rw [← h] at hp
  have e : y⁻ * y = 0 - (y⁻)ᴴ * y⁻ := by
    calc
      y⁻ * y = y⁻ * (y⁺ - y⁻) := congrArg (y⁻ * ·) (CFC.posPart_sub_negPart y hy).symm
      _ = _ := by rw [mul_sub, CFC.negPart_mul_posPart, hn]
  rw [e, tr_sub, tr_zero, ← q, sub_nonneg] at hp
  exact (CFC.negPart_eq_zero_iff y hy).mp ((q_eq_zero _).mp (le_antisymm hp (q_pos _)))

theorem E_schwarz (x : M d) : (E A x)ᴴ * E A x ≤ E A (xᴴ * x) := by
  have h := E_pos A (posSemidef_conjTranspose_mul_self (x - E A x)).nonneg
  rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub,
    E_right A xᴴ (E_mem A x), E_left A (mem_adj (E_mem A x)) x,
    E_fix A (A.mul_mem (mem_adj (E_mem A x)) (E_mem A x)), E_adj] at h
  simpa only [sub_self, sub_zero, sub_nonneg] using h

/-- Trace projection preserves the ambient operator unit ball. -/
theorem E_contract {x : M d} (hx : ‖x‖ ≤ 1) : ‖E A x‖ ≤ 1 := by
  letI := operator d
  have h := E_pos A (sub_nonneg.mpr (gram_le hx))
  rw [map_sub, E_one, sub_nonneg] at h
  have h' := (CStarAlgebra.norm_le_one_iff_of_nonneg ((E A x)ᴴ * E A x)
    (posSemidef_conjTranspose_mul_self (E A x)).nonneg).mpr ((E_schwarz A x).trans h)
  rwa [← star_eq_conjTranspose, CStarRing.norm_star_mul_self, ← sq,
    sq_le_one_iff₀ (norm_nonneg _)] at h'

#print axioms E_best
#print axioms E_contract

end
end MIPStar.Connes.Block
