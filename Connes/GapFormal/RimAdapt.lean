import Connes.GapFormal.RimPlane

/-! costincidence.tex. The subspace of one slot in an adapted basis (sec:incidence). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
open Module Connes.Dinur Connes.Dinur.BridgePath

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)

namespace Split

variable {I J : Type} (b : Basis (I ⊕ J) F V) (d : I → F)

/-- Diagonal on the span, all dual coordinates on its complement. -/
def top : V →ₗ[F] Dual F V :=
  b.constr F (Sum.elim (fun i => d i • b.toDual (b (.inl i)))
    (fun j => b.toDual (b (.inr j))))

/-- Second projection to the active span. -/
def low : V →ₗ[F] V :=
  b.constr F (Sum.elim (fun i => b (.inl i)) (fun _ => 0))

/-- Only the complement is randomized in each coset. -/
def tail : V →ₗ[F] V := LinearMap.id - low b

/-- The coordinate projection fixes basis vectors inside the active span. -/
lemma low_in (i : I) : low b (b (.inl i)) = b (.inl i) := by
  rw [low,b.constr_basis]; rfl

/-- The projection kills each complementary basis vector. -/
lemma low_out (j : J) : low b (b (.inr j)) = 0 := by
  rw [low,b.constr_basis]; rfl

/-- The complementary map fixes each outside basis vector. -/
lemma out (j : J) : tail b (b (.inr j)) = b (.inr j) := by
  rw [tail,LinearMap.sub_apply,LinearMap.id_apply,low_out,sub_zero]

/-- The active projection vanishes on the complementary part. -/
lemma kills (v : V) : low b (tail b v) = 0 := by
  have h : (low b).comp (tail b) = 0 := by
    apply b.ext
    rintro (i|j)
    · rw [LinearMap.comp_apply,tail,LinearMap.sub_apply,LinearMap.id_apply,
        low_in,sub_self,map_zero,LinearMap.zero_apply]
    · rw [LinearMap.comp_apply,out,low_out,LinearMap.zero_apply]
  exact DFunLike.congr_fun h v

/-- Evaluate the diagonal form on an active basis vector. -/
lemma top_in (i : I) (x : V) : top b d (b (.inl i)) x = d i*b.repr x (.inl i) := by
  simp only [top,b.constr_basis,Sum.elim_inl,LinearMap.smul_apply,smul_eq_mul,
    b.toDual_apply_right]

/-- Evaluate the diagonal form on a complementary basis vector. -/
lemma top_out (j : J) (x : V) : top b d (b (.inr j)) x = b.repr x (.inr j) := by
  simp only [top,b.constr_basis,Sum.elim_inr,b.toDual_apply_right]

/-- The two forms agree after swapping the projected arguments. -/
lemma symmetry (x y : V) : top b d x (low b y) = top b d y (low b x) := by
  let B := (low b).dualMap.comp (top b d)
  have h : B = B.flip := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change top b d (b i) (low b (b j)) = top b d (b j) (low b (b i))
    cases i <;> cases j <;>
      simp only [low_in,low_out,map_zero,top_in,top_out,b.repr_self_apply,
        Sum.inl.injEq,reduceCtorEq,ite_false]
    split_ifs with e f g <;> (subst_vars; simp_all)
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-! Parametrization of a plane and its sampled cosets (sec:incidence). -/
section
variable (P : Pairing F V)

/-- Construct a compatible plane from the adapted basis and diagonal. -/
def plane : Plane P where
  u := P.form.symm.toLinearMap.comp (top b d)
  w := low b
  symmetry x y := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    exact symmetry b d x y

/-- The first plane coordinate represents the diagonal form. -/
lemma paired (z x : V) : P.form ((plane b d P).u z) x = top b d z x := by
  simp only [plane,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

/-- Select one active basis vector and add a random complement before scaling. -/
def draw (i : I) (a : F) (v : V) : V := a • (b (.inl i) + tail b v)

/-- The second coordinate retains only the scaled active basis vector. -/
lemma second (i : I) (a : F) (v : V) :
    (plane b d P).w (draw b i a v) = a • b (.inl i) := by
  rw [draw,map_smul,map_add]
  change a • (low b (b (.inl i)) + low b (tail b v)) = _
  rw [low_in,kills,add_zero]

/-- Evaluate the diagonal form against any active basis vector. -/
lemma at_basis (i j : I) (a : F) (v : V) :
    top b d (draw b i a v) (b (.inl j)) =
      if i = j then a*d i else 0 := by
  have h : top b d (tail b v) (b (.inl j)) = 0 := by
    rw [← low_in b j,symmetry,kills,map_zero]
  simp only [draw,map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,
    smul_eq_mul,h,add_zero,top_in,b.repr_self_apply,Sum.inl.injEq]
  by_cases e : i = j
  · subst j; simp
  · simp only [if_neg e,if_neg (Ne.symm e),mul_zero]

/-- Compute the pairing with a multiple of the selected axis. -/
lemma diagonal (i : I) (a l : F) (v : V) :
    P.form ((plane b d P).u (draw b i a v)) (l • b (.inl i)) = l*a*d i := by
  rw [paired,map_smul,smul_eq_mul,at_basis,if_pos rfl,mul_assoc]

end

/-! Averaging the complement kills exterior frequencies (sec:incidence). -/

/-- Membership in the span of the active basis vectors. -/
def Inside [Fintype I] (x : V) := ∃ g : I → F, ∑ i, g i • b (.inl i) = x

/-- Scaled functional on the complementary component. -/
def rest (x : V) (a : F) : Dual F V := a • (((top b d).flip x).comp (tail b))

variable [Fintype I] [Fintype J]

/-- An exterior frequency gives a nonzero functional on the complement. -/
lemma nonzero (x : V) {a : F} (ha : a ≠ 0) (hx : ¬Inside b x) :
    rest b d x a ≠ 0 := by
  intro h
  apply hx
  refine ⟨fun i => b.repr x (.inl i),?_⟩
  have k (j : J) : b.repr x (.inr j) = 0 := by
    have v : a*top b d (tail b (b (.inr j))) x = 0 := DFunLike.congr_fun h (b (.inr j))
    rw [out,top_out] at v
    exact (mul_eq_zero.mp v).resolve_left ha
  have e := b.sum_repr x
  rw [Fintype.sum_sum_type] at e
  simpa only [k,zero_smul,sum_const_zero,add_zero] using e

variable [CharP F 2] [Fintype V]

/-- Averaging the complement annihilates the exterior phase. -/
lemma outside (i : I) (x : V) {a : F} (ha : a ≠ 0) (hx : ¬Inside b x) :
    (U V).E (fun v => phase (top b d (draw b i a v) x)) = 0 := by
  have e (v : V) : top b d (draw b i a v) x =
      a * top b d (b (.inl i)) x - rest b d x a v := by
    simp only [draw,map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,
      smul_eq_mul,rest,LinearMap.flip_apply,LinearMap.comp_apply,CharTwo.sub_eq_add,mul_add]
  simp only [e,phase_sub,Draw.E,Draw.uniform,← mul_sum,phase_sum,
    BridgeFourier.bit_false (nonzero b d x ha hx),mul_zero]

end Split

/-! Nontrivial expansions have a common second index (sec:incidence). -/
section
variable {I : Type} [DecidableEq I] {w : I → V} {s t : Finset I} {x : V}

/-- Representation by a linear combination supported on a finite index set. -/
def expansion (F : Type) [Field F] [Module F V] (w : I → V) (s : Finset I) (x : V) :=
  ∃ a : I → F, ∑ i ∈ s, a i • w i = x

/-- Express the restricted linear combination as a sum over the smaller set. -/
private lemma restrict_sum (h : s ⊆ t) (a : I → F) :
    ∑ i : ↥t, (if i.val ∈ s then a i.val else 0) • w i =
    ∑ i ∈ s, a i • w i := by
  rw [sum_coe_sort t (fun i => (if i ∈ s then a i else 0) • w i)]
  simp only [ite_smul,zero_smul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]

/-- A necessary nonzero coefficient forces the index into a second representation. -/
lemma forced (h : LinearIndependent F (fun i : ↥(s ∪ t) => w i))
    {a : I → F} (ha : ∑ i ∈ s, a i • w i = x)
    {k : I} (hk : k ∈ s) (nz : a k ≠ 0) (ht : expansion F w t x) : k ∈ t := by
  obtain ⟨b,hb⟩ := ht
  have p := (restrict_sum (w:=w) (subset_union_left (s₂:=t)) a).trans ha
  have r := (restrict_sum (w:=w) (subset_union_right (s₁:=s)) b).trans hb
  have e := (Fintype.linearIndependent_iffₛ.mp h _ _ (p.trans r.symm))
    ⟨k,mem_union.mpr (Or.inl hk)⟩
  by_contra hn
  exact nz (by simpa only [if_pos hk,if_neg hn] using e)

/-- A vector outside the selected axis needs a common additional active index. -/
lemma other_index {j : I} (h : j ∈ s) (g : expansion F w s x)
    (k : ¬∃ a : F, a • w j = x) :
    ∃ l ∈ s, l ≠ j ∧ ∀ t : Finset I,
      LinearIndependent F (fun i : ↥(s ∪ t) => w i) → expansion F w t x → l ∈ t := by
  obtain ⟨a,ha⟩ := g
  by_cases e : ∃ l ∈ s, l ≠ j ∧ a l ≠ 0
  · obtain ⟨l,hl,n,b⟩ := e
    exact ⟨l,hl,n,fun _ m => forced m ha hl b⟩
  push Not at e
  apply False.elim
  apply k
  exact ⟨a j,(sum_eq_single_of_mem j h (f:=fun i => a i • w i)
    (fun i hi hn => by simp only [e i hi hn,zero_smul])).symm.trans ha⟩

end

/-! The basis and diagonal at each slot (sec:incidence). -/
variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)

/-- Membership in an active set is equivalent to inclusion in the assigned slots. -/
lemma belongs_direction {t : Label} {j : Index} :
    j ∈ active C.slots t ↔ t ∈ C.slots j := by
  simp [active]

namespace Chart

/-- Recover the diagonal index of an incident label. -/
def idx (C : Chart) (t : Label) (j : ↥(active C.slots t)) : Diag :=
  (C.order j).symm ⟨t,belongs_direction.mp j.property⟩

/-- View a diagonal position as an active index at its label. -/
def point (C : Chart) (j : Index) (i : Diag) : ↥(active C.slots (C.slot j i)) :=
  ⟨j,C.belongs j i⟩

/-- The two incidence index maps undo one another. -/
lemma idx_point (C : Chart) (j : Index) (i : Diag) :
    C.idx (C.slot j i) (C.point j i) = i := (C.order j).symm_apply_apply i

end Chart

namespace Vectors

/-- Index set active at a single label. -/
abbrev Site (C : Chart) (t : Label) := ↥(active C.slots t)

/-- The active vectors at one label are linearly independent. -/
lemma one (t : Label) : LinearIndependent F (fun j : Site C t => W.w j) := by
  have h := W.free t t
  rw [union_idempotent] at h
  exact h

/-- Complementary indices in an extension of the active family to a basis. -/
abbrev Rest (t : Label) := ↥(Basis.sumExtendIndex (W.one t))

/-- Choose an adapted basis extending all active vectors. -/
def basis (t : Label) : Basis (Site C t ⊕ W.Rest t) F V := Basis.sumExtend (W.one t)

/-- The adapted basis agrees with the sampled vectors on active indices. -/
lemma basis_site (t : Label) (i : Site C t) : W.basis t (.inl i) = W.w i := by
  simp only [basis,Basis.sumExtend,Basis.reindex_apply,Equiv.symm_symm,
    Basis.extend_apply_self]
  rfl

/-- Assign an adapted plane to each label. -/
def plane (t : Label) := Split.plane (W.basis t) (d ∘ C.idx t) P

/-- Membership in the active span gives an expansion using the sampled vectors. -/
lemma expand (t : Label) {x : V} (h : Split.Inside (W.basis t) x) :
    expansion F W.w (active C.slots t) x := by
  obtain ⟨f,hf⟩ := h
  let a (j : Index) := if h : j ∈ active C.slots t then f ⟨j,h⟩ else 0
  refine ⟨a,?_⟩
  rw [← sum_coe_sort]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hf
  simp only [a,dif_pos i.property,basis_site]

end Vectors

end MIPStar.GapFormal.ScalePrice.Incidence
