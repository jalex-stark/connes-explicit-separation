module

public import Connes.Block.Expectation
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
/-! Polar extension in a finite star subalgebra, NORMALIZATION.md §§6.1 and 6.3.
Use invertible scalar shifts (as in the GYZ supplement, MatrixSubalgebraInvertibleDensity)
and the closedness of the positive polar relation under projection along compact fibers. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} (A : Alg d)

/-- The unitaries of a subalgebra, expressed in the ambient matrix coordinates. -/
def unitsOf : Set (M d) := {u | u ∈ A ∧ u ∈ unitary (M d)}

theorem compact_units : IsCompact (unitsOf A) := by
  apply (isCompact_closedBall (0 : M d) 1).of_isClosed_subset
    ((alg_closed A).inter isClosed_unitary)
  intro u hu
  simpa only [Metric.mem_closedBall, dist_zero_right] using unit_norm hu.2

theorem dense_units {x : M d} (hx : x ∈ A) :
    x ∈ closure {y : M d | y ∈ A ∧ IsUnit y} := by
  let f : ℂ → M d := fun z => x - z • 1
  have hf : Continuous f := continuous_const.sub (continuous_id.smul continuous_const)
  have hz : (0 : ℂ) ∈ closure (spectrum ℂ x)ᶜ := (x.finite_spectrum.countable.dense_compl ℂ) 0
  have hs : f '' (spectrum ℂ x)ᶜ ⊆ {y : M d | y ∈ A ∧ IsUnit y} := by
    rintro y ⟨z, hz, rfl⟩
    refine ⟨A.sub_mem hx (A.smul_mem A.one_mem z), ?_⟩
    have hi : IsUnit (algebraMap ℂ (M d) z - x) := by
      simpa only [Set.mem_compl_iff, spectrum.mem_iff, not_not] using hz
    simpa only [Algebra.algebraMap_eq_smul_one, neg_sub] using hi.neg
  have him := image_closure_subset_closure_image hf (s := (spectrum ℂ x)ᶜ)
  have : f 0 ∈ closure {y : M d | y ∈ A ∧ IsUnit y} :=
    closure_mono hs (him ⟨0, hz, rfl⟩)
  simpa only [f, zero_smul, sub_zero] using this

theorem cancel_mem {u t : M d} (ht : t ∈ A) (hi : IsUnit t) (h : u*t ∈ A) :
    u ∈ A := by
  letI : FiniteDimensional ℂ A :=
    FiniteDimensional.of_injective A.subtype.toLinearMap Subtype.val_injective
  let T : A →ₗ[ℂ] A := LinearMap.mulRight ℂ ⟨t,ht⟩
  have inj : Function.Injective T := by
    intro x y hxy
    exact Subtype.ext (hi.mul_right_cancel (congrArg Subtype.val hxy))
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective inj ⟨u*t,h⟩
  have he : v.val = u := hi.mul_right_cancel (congrArg Subtype.val hv)
  exact he ▸ v.property

theorem polar_of_invertible {x : M d} (hx : x ∈ A) (hi : IsUnit x) :
    ∃ u ∈ unitsOf A, 0 ≤ uᴴ*x := by
  obtain ⟨u, hu, he⟩ := QInfo.exists_unitary_mul_abs x
  have hD : CFC.abs x ∈ A :=
    root_mem A (A.mul_mem (mem_adj hx) hx) (posSemidef_conjTranspose_mul_self _).nonneg
  have h1 : uᴴ * x = CFC.abs x := by
    conv_lhs => rw [he, ← Matrix.mul_assoc, unit_L hu, one_mul]
  have hii : IsUnit (CFC.abs x) := by
    rw [← h1]
    exact (Unitary.isUnit_coe (U := ⟨uᴴ,unit_adj hu⟩)).mul hi
  refine ⟨u, ⟨cancel_mem A hD hii (by rwa [← he]), hu⟩, ?_⟩
  rw [h1]
  exact CFC.abs_nonneg _

/-- Polar extension, including singular elements. -/
theorem polar_in {x : M d} (hx : x ∈ A) : ∃ u ∈ unitsOf A, 0 ≤ uᴴ*x := by
  letI := operator d
  letI : CompactSpace (unitsOf A) := isCompact_iff_compactSpace.mp (compact_units A)
  let S := {p : M d × unitsOf A | 0 ≤ (p.2.val)ᴴ * p.1}
  have hc : IsClosed S :=
    isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_snd).star.mul continuous_fst)
  have hf : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace _ hc
  have hs : {y : M d | y ∈ A ∧ IsUnit y} ⊆ Prod.fst '' S := by
    intro y hy
    obtain ⟨u, hu, hp⟩ := polar_of_invertible A hy.1 hy.2
    exact ⟨(y,⟨u,hu⟩),hp,rfl⟩
  obtain ⟨⟨y,u⟩,hp,e⟩ := closure_minimal hs hf (dense_units A hx)
  change y = x at e
  subst y
  exact ⟨u.val,u.property,hp⟩

/-- Each contraction is the midpoint of two algebra unitaries. -/
theorem two_unitaries {x : M d} (hx : x ∈ A) (hn : ‖x‖ ≤ 1) :
    ∃ u ∈ unitsOf A, ∃ v ∈ unitsOf A, u + v = x + x := by
  obtain ⟨u, hu, hp⟩ := polar_in A hx
  let y := uᴴ*x
  have hy : IsSelfAdjoint y := hp.isSelfAdjoint
  have hyA : y ∈ A := A.mul_mem (mem_adj hu.1) hx
  have hyn : ‖y‖ ≤ 1 := hmul (hadj (unit_norm hu.2)) hn
  have ht : 0 ≤ 1 - y^2 := by
    rw [sub_nonneg, sq]
    simpa only [← star_eq_conjTranspose, hy.star_eq] using gram_le hyn
  let v := y + Complex.I • CFC.sqrt (1 - y^2)
  letI := operator d
  have hv : v ∈ unitary (M d) := hy.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary _ hyn
  have hvA : v ∈ A :=
    A.add_mem hyA (A.smul_mem (root_mem A (A.sub_mem A.one_mem (A.pow_mem hyA _)) ht) _)
  refine ⟨u*v, ⟨A.mul_mem hu.1 hvA, mul_mem hu.2 hv⟩, u*vᴴ,
    ⟨A.mul_mem hu.1 (mem_adj hvA), mul_mem hu.2 (unit_adj hv)⟩, ?_⟩
  have e : vᴴ = y - Complex.I • CFC.sqrt (1-y^2) :=
    selfAdjoint.star_coe_unitarySelfAddISMul ⟨y,hy⟩ hyn
  have uy : u*y = x := by rw [show y = uᴴ*x from rfl, ← Matrix.mul_assoc, unit_R hu.2, one_mul]
  rw [← mul_add, e]
  unfold v
  rw [add_add_sub_cancel, mul_add, uy]

variable [NeZero d]

/-- A polar unitary in the subalgebra minimizes distance even against ambient unitaries. -/
theorem polar_best {x : M d} (hx : x ∈ A) (v : unitary (M d)) :
    ∃ u ∈ unitsOf A, q (x-u) ≤ q (x-v.val) := by
  obtain ⟨u, hu, hp⟩ := polar_in A hx
  refine ⟨u, hu, ?_⟩
  have hn : ‖uᴴ*v.val‖ ≤ 1 := hmul (hadj (unit_norm hu.2)) (unit_norm v.prop)
  have t := QInfo.PosSemidef.norm_trace_mul_le hp.posSemidef (uᴴ*v.val)
  have k := t.trans (mul_le_of_le_one_right (QInfo.PosSemidef.trace_re_nonneg hp.posSemidef) hn)
  have hh : (uᴴ*x) * (uᴴ*v.val) = xᴴ*v.val := by
    conv_lhs => lhs; rw [← hp.isSelfAdjoint.star_eq]
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc u, unit_R hu.2, one_mul]
  rw [hh] at k
  have hk : ip x v.val ≤ ip u x :=
    div_le_div_of_nonneg_right ((Complex.re_le_norm _).trans k) (Nat.cast_nonneg _)
  rw [ip_comm u] at hk
  rw [q_expand, q_expand, q_unit hu.2, q_unit v.prop, ← ip, ← ip]
  linarith only [hk]

#print axioms two_unitaries
#print axioms polar_best

end
end MIPStar.Connes.Block
