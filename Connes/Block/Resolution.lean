module

public import Connes.Block.Expectation
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
/-! Simultaneous central spectral resolutions, NORMALIZATION.md §6.1.
Only central projection families are required. Common refinements are allowed to
contain zero projections. This avoids choices of labels for empty intersections. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

/-- Center in the ambient matrix coordinates. -/
def Z (A : Alg d) : Alg d := A ⊓ StarSubalgebra.centralizer ℂ (A : Set (M d))

theorem memZ {A : Alg d} {z : M d} : z ∈ Z A ↔ z ∈ A ∧ ∀ x ∈ A, z*x = x*z := by
  constructor
  · intro h
    exact ⟨h.1,fun x hx => (((StarSubalgebra.mem_centralizer_iff ℂ).mp h.2 x hx).1).symm⟩
  · rintro ⟨hz,h⟩
    exact ⟨hz,(StarSubalgebra.mem_centralizer_iff ℂ).mpr (fun x hx =>
      ⟨(h x hx).symm,(h _ (A.star_mem' hx)).symm⟩)⟩

/-- A finite central partition of the identity in a matrix star subalgebra. -/
structure Resolution (A : Alg d) where
  I : Type
  [fin : Fintype I]
  p : I → M d
  cen : ∀ i, p i ∈ Z A
  adj : ∀ i, (p i)ᴴ = p i
  idem : ∀ i, p i * p i = p i
  orth : ∀ i j, i ≠ j → p i * p j = 0
  total : ∑ i, p i = 1

attribute [instance] Resolution.fin

namespace Resolution

variable {A : Alg d} (P : Resolution A)

theorem mem (i : P.I) : P.p i ∈ A := (memZ.mp (P.cen i)).1

theorem comm (i : P.I) {x : M d} (hx : x ∈ A) : P.p i * x = x * P.p i :=
  (memZ.mp (P.cen i)).2 _ hx

theorem pos (i : P.I) : 0 ≤ P.p i := by
  have h := (posSemidef_conjTranspose_mul_self (P.p i)).nonneg
  rwa [P.adj, P.idem] at h

theorem norm (i : P.I) : ‖P.p i‖ ≤ 1 := by
  have h : ‖star (P.p i) * P.p i‖ = ‖P.p i‖ * ‖P.p i‖ :=
    CStarRing.norm_star_mul_self
  rw [star_eq_conjTranspose, P.adj, P.idem] at h
  nlinarith

/-- The single-block resolution. -/
def trivialPart (A : Alg d) : Resolution A where
  I := Unit
  p := fun _ => 1
  cen _ := (Z A).one_mem
  adj _ := conjTranspose_one
  idem _ := one_mul _
  orth i j h := False.elim (h (Subsingleton.elim _ _))
  total := by simp

theorem shuffle (Q : Resolution A) (i k : P.I) (j l : Q.I) :
    (P.p i * Q.p j) * (P.p k * Q.p l) = (P.p i * P.p k) * (Q.p j * Q.p l) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q.p j), Q.comm j (P.mem k)]
  simp only [Matrix.mul_assoc]

/-- Common refinement within a single center. The partitions for distinct algebras
are never assumed to commute. -/
def refineWith (Q : Resolution A) : Resolution A where
  I := P.I × Q.I
  p := fun a => P.p a.1 * Q.p a.2
  cen a := (Z A).mul_mem (P.cen _) (Q.cen _)
  adj a := by rw [conjTranspose_mul, P.adj, Q.adj, Q.comm _ (P.mem _)]
  idem a := by rw [P.shuffle, P.idem, Q.idem]
  orth a b h := by
    rw [P.shuffle]
    by_cases e : a.1 = b.1
    · rw [Q.orth _ _ (fun h' => h (Prod.ext e h')), mul_zero]
    · rw [P.orth _ _ e, zero_mul]
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Q.total, mul_one, P.total]

/-- The given matrix acts by a real scalar on each block. -/
def scalar (x : M d) : Prop := ∀ i, ∃ t : ℝ, x * P.p i = t • P.p i

theorem scalar_left (Q : Resolution A) {x : M d} (h : P.scalar x) :
    (P.refineWith Q).scalar x := by
  intro a
  obtain ⟨t,h⟩ := h a.1
  refine ⟨t,?_⟩
  change x * (P.p a.1 * Q.p a.2) = t • (P.p a.1 * Q.p a.2)
  rw [← Matrix.mul_assoc, h, smul_mul_assoc]

theorem scalar_right (Q : Resolution A) {x : M d} (h : Q.scalar x) :
    (P.refineWith Q).scalar x := by
  intro a
  obtain ⟨t,h⟩ := h a.2
  refine ⟨t,?_⟩
  change x * (P.p a.1 * Q.p a.2) = t • (P.p a.1 * Q.p a.2)
  rw [P.comm _ (Q.mem _), ← Matrix.mul_assoc, h, smul_mul_assoc]

end Resolution

/-- Spectral projections of a central selfadjoint element. -/
theorem spectral_resolution {A : Alg d} {x : M d} (hx : x ∈ Z A) (h : IsSelfAdjoint x) :
    ∃ P : Resolution A, P.scalar x := by
  classical
  letI : Fintype (spectrum ℝ x) := Fintype.ofFinite _
  let f (i : spectrum ℝ x) (t : ℝ) : ℝ := if t = i.val then 1 else 0
  have hc (i) : ContinuousOn (f i) (spectrum ℝ x) := x.finite_real_spectrum.continuousOn _
  let P : Resolution A := {
    I := spectrum ℝ x
    p := fun i => cfc (f i) x
    cen := fun i => functional_mem (Z A) hx h (f i)
    adj := by
      intro i
      rw [← star_eq_conjTranspose, ← cfc_star]
      simp only [star_trivial]
    idem := by
      intro i
      rw [← cfc_mul _ _ _ (hc i) (hc i)]
      apply cfc_congr
      intro t _
      by_cases e : t = i.val <;> simp [f,e]
    orth := by
      intro i j hij
      rw [← cfc_mul _ _ _ (hc i) (hc j), ← cfc_zero ℝ x]
      apply cfc_congr
      intro t _
      by_cases e : t = i.val
      · have k : t ≠ j.val := fun a => hij (Subtype.ext (e.symm.trans a))
        simp only [f,ite_eq_right k,mul_zero,Pi.zero_apply]
      · simp [f,e]
    total := by
      rw [← cfc_sum_univ f x hc, ← cfc_const_one ℝ x h]
      apply cfc_congr
      intro t ht
      rw [Finset.sum_apply]
      let a : spectrum ℝ x := ⟨t,ht⟩
      rw [sum_eq_single a]
      · simp [f,a]
      · intro i _ hi
        exact ite_eq_right (fun e => hi (Subtype.ext (Eq.symm e)))
      · exact fun he => False.elim (he (mem_univ _))
  }
  refine ⟨P,?_⟩
  intro i
  change ∃ r : ℝ, x * cfc (f i) x = r • cfc (f i) x
  refine ⟨i.val,?_⟩
  calc
    x * cfc (f i) x = cfc (fun t => t * f i t) x := by
      rw [cfc_mul (fun t => t) _ _ continuousOn_id (hc i), cfc_id' ℝ x h]
    _ = i.val • cfc (f i) x := by
      rw [← cfc_const_mul _ _ _ (hc i)]
      apply cfc_congr
      intro t _
      by_cases e : t = i.val <;> simp [f,e]

theorem joint_resolution (A : Alg d) (s : Finset (M d))
    (h : ∀ x ∈ s, x ∈ Z A ∧ IsSelfAdjoint x) :
    ∃ P : Resolution A, ∀ x ∈ s, P.scalar x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Resolution.trivialPart A, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨P,hP⟩ := ih (fun a ha => h a (mem_insert_of_mem ha))
    obtain ⟨hz,hs⟩ := h x (mem_insert_self _ _)
    obtain ⟨Q,hQ⟩ := spectral_resolution hz hs
    refine ⟨P.refineWith Q,?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact P.scalar_right Q hQ
    · exact P.scalar_left Q (hP _ ha)

/-- All central selfadjoints are scalar on a common finite family. -/
theorem central_resolution (A : Alg d) :
    ∃ P : Resolution A, ∀ x ∈ Z A, IsSelfAdjoint x → P.scalar x := by
  let S : Set (M d) := {x | x ∈ Z A ∧ IsSelfAdjoint x}
  obtain ⟨s,hs,_,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  obtain ⟨P,hP⟩ := joint_resolution A s (fun x hx => hs hx)
  refine ⟨P,?_⟩
  intro x hx h
  have hm : x ∈ Submodule.span ℝ (s : Set (M d)) :=
    he.symm ▸ Submodule.subset_span (s := S) (show x ∈ S from ⟨hx,h⟩)
  clear hx h
  induction hm using Submodule.span_induction with
  | mem x hx => exact hP x hx
  | zero => exact fun i => ⟨0,by rw [zero_mul, zero_smul]⟩
  | add x y _ _ h1 h2 =>
    intro i
    obtain ⟨a,ha⟩ := h1 i
    obtain ⟨b,hb⟩ := h2 i
    exact ⟨a+b,by rw [add_mul, ha, hb, add_smul]⟩
  | smul r x _ h =>
    intro i
    obtain ⟨a,ha⟩ := h i
    exact ⟨r*a,by rw [smul_mul_assoc, ha, smul_smul]⟩

#print axioms spectral_resolution
#print axioms central_resolution

end
end MIPStar.Connes.Block
