module

public import Connes.Win.Statement

@[expose] public section
/-! The regular Hilbert space for SQUARES.md §2.
A label consists of two matrix indices and a group element. To implement the
opposite action we swap the two indices and invert the group coordinate. -/
namespace MIPStar.Connes.Win

open ContinuousLinearMap
open scoped InnerProductSpace lp

noncomputable section

/-- The two possible orientations of the trace space. -/
inductive Face where
  | L
  | R

/-- Canonical basis of the Hilbert space on an arbitrary set. -/
def e {ι : Type} : HilbertBasis ι ℂ ℓ²(ι, ℂ) := ⟨LinearIsometryEquiv.refl ℂ _⟩

theorem e_inner {ι : Type} [DecidableEq ι] (i j : ι) :
    ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := by
  exact (orthonormal_iff_ite.mp e.orthonormal) i j

theorem e_ext {ι : Type} {x y : ℓ²(ι, ℂ)}
    (h : ∀ i : ι, ⟪e i,x⟫_ℂ = ⟪e i,y⟫_ℂ) : x = y := by
  apply e.repr.injective
  apply lp.ext
  funext i
  rw [e.repr_apply_apply,e.repr_apply_apply]
  exact h i

theorem e_op_ext {ι : Type} {T U : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)}
    (h : ∀ i : ι, T (e i) = U (e i)) : T = U := by
  have hd : Dense (Submodule.span ℂ (Set.range (e (ι := ι))) : Set ℓ²(ι, ℂ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, e.dense_span]
    rfl
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨i,rfl⟩
  exact h i

/-- The fourfold amplified regular representation space. -/
abbrev H (G : Type) := ℓ²(Fin 4 × Fin 4 × G, ℂ)

/-- A single column of the amplified regular representation. -/
abbrev K (G : Type) := ℓ²(Fin 4 × G, ℂ)

/-- Bounded operators on the representation space. -/
abbrev Op (G : Type) := H G →L[ℂ] H G

variable {G : Type} [Group G]

/-- Basis vector as viewed from either side of the trace space. -/
def delta (s : Face) (i k : Fin 4) (g : G) : H G :=
  match s with
  | .L => e (i,k,g)
  | .R => e (k,i,g⁻¹)

theorem delta_R (i k : Fin 4) (g : G) : delta .R i k g = delta .L k i g⁻¹ := rfl

theorem delta_L (i k : Fin 4) (g : G) : delta .L i k g = delta .R k i g⁻¹ := by
  rw [delta_R, inv_inv]

theorem delta_inner [DecidableEq G] (s : Face) (i k l n : Fin 4) (g h : G) :
    ⟪delta s i k g,delta s l n h⟫_ℂ = if i = l ∧ k = n ∧ g = h then 1 else 0 := by
  cases s <;> simp [delta, e_inner, and_assoc, and_comm, and_left_comm]

theorem op_ext (s : Face) {T U : Op G}
    (h : ∀ i k g, T (delta s i k g) = U (delta s i k g)) : T = U := by
  apply e_op_ext
  rintro ⟨i,k,g⟩
  cases s
  · exact h i k g
  · exact (show T (delta .L i k g) = U (delta .L i k g) by rw [delta_L, h])

/-- Insert a column translated by a group element. -/
def translated (s : Face) (i : Fin 4) (u : G) (t : Fin 4 × G) : H G :=
  delta s i t.1 (u * t.2)

theorem orth (s : Face) (i : Fin 4) (u : G) : Orthonormal ℂ (translated s i u) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨k,g⟩ ⟨n,h⟩
  simp [translated,delta_inner]

/-- Isometric inclusion of one translated column. -/
def wire (s : Face) (i : Fin 4) (u : G) : K G →L[ℂ] H G :=
  (orth s i u).orthogonalFamily.linearIsometry.toContinuousLinearMap

theorem wire_apply (s : Face) (i k : Fin 4) (u g : G) :
    wire s i u (e (k,g)) = delta s i k (u*g) := by
  classical
  have he : e (k,g) = lp.single 2 (k,g) 1 := e.repr_self _
  rw [he]
  change (orth s i u).orthogonalFamily.linearIsometry (lp.single 2 (k,g) (1 : ℂ)) = _
  rw [OrthogonalFamily.linearIsometry_apply_single]
  exact one_smul ℂ (translated s i u (k,g))

#print axioms wire_apply

end
end MIPStar.Connes.Win
