import Connes.GapFormal.RimPlane

/-! costincidence.tex. The subspace of one slot in an adapted basis. -/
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

/-- Diagonal on the span, all dual coordinates on its complement (sec:incidence). -/
def top : V →ₗ[F] Dual F V :=
  b.constr F (Sum.elim (fun i => d i • b.toDual (b (.inl i)))
    (fun j => b.toDual (b (.inr j))))

/-- Second projection to the active span (sec:incidence). -/
def low : V →ₗ[F] V :=
  b.constr F (Sum.elim (fun i => b (.inl i)) (fun _ => 0))

/-- Only the complement is randomized in each coset (sec:incidence). -/
def tail : V →ₗ[F] V := LinearMap.id - low b

/-- The coordinate projection fixes basis vectors inside the active span (sec:incidence). -/
lemma low_in (i : I) : low b (b (.inl i)) = b (.inl i) := by
  rw [low,b.constr_basis]; rfl

/-- The projection kills each complementary basis vector (sec:incidence). -/
lemma low_out (j : J) : low b (b (.inr j)) = 0 := by
  rw [low,b.constr_basis]; rfl

/-- The complementary map fixes each outside basis vector (sec:incidence). -/
lemma out (j : J) : tail b (b (.inr j)) = b (.inr j) := by
  rw [tail,LinearMap.sub_apply,LinearMap.id_apply,low_out,sub_zero]

/-- The active projection vanishes on the complementary part (sec:incidence). -/
lemma kills (v : V) : low b (tail b v) = 0 := by
  have h : (low b).comp (tail b) = 0 := by
    apply b.ext
    rintro (i|j)
    · rw [LinearMap.comp_apply,tail,LinearMap.sub_apply,LinearMap.id_apply,
        low_in,sub_self,map_zero,LinearMap.zero_apply]
    · rw [LinearMap.comp_apply,out,low_out,LinearMap.zero_apply]
  exact DFunLike.congr_fun h v

/-- Evaluate the diagonal form on an active basis vector (sec:incidence). -/
lemma top_in (i : I) (x : V) : top b d (b (.inl i)) x = d i*b.repr x (.inl i) := by
  simp only [top,b.constr_basis,Sum.elim_inl,LinearMap.smul_apply,smul_eq_mul,
    b.toDual_apply_right]

/-- Evaluate the diagonal form on a complementary basis vector (sec:incidence). -/
lemma top_out (j : J) (x : V) : top b d (b (.inr j)) x = b.repr x (.inr j) := by
  simp only [top,b.constr_basis,Sum.elim_inr,b.toDual_apply_right]

/-- The two forms agree after swapping the projected arguments (sec:incidence). -/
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

end Split
#print axioms Split.kills
#print axioms Split.symmetry
end MIPStar.GapFormal.ScalePrice.Incidence
