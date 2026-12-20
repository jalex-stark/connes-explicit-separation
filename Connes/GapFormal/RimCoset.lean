import Connes.GapFormal.RimSplit

/-! costincidence.tex. Parametrization of a plane and its sampled cosets. -/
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

variable (P : Pairing F V)

/-- Construct a compatible plane from the adapted basis and diagonal (sec:incidence). -/
def plane : Plane P where
  u := P.form.symm.toLinearMap.comp (top b d)
  w := low b
  symmetry x y := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    exact symmetry b d x y

/-- The first plane coordinate represents the diagonal form (sec:incidence). -/
lemma paired (z x : V) : P.form ((plane b d P).u z) x = top b d z x := by
  simp only [plane,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

/-- Select one active basis vector and add a random complement before scaling (sec:incidence). -/
def draw (i : I) (a : F) (v : V) : V := a • (b (.inl i) + tail b v)

/-- The second coordinate retains only the scaled active basis vector (sec:incidence). -/
lemma second (i : I) (a : F) (v : V) :
    (plane b d P).w (draw b i a v) = a • b (.inl i) := by
  rw [draw,map_smul,map_add]
  change a • (low b (b (.inl i)) + low b (tail b v)) = _
  rw [low_in,kills,add_zero]

/-- Evaluate the diagonal form against any active basis vector (sec:incidence). -/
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

/-- Compute the pairing with a multiple of the selected axis (sec:incidence). -/
lemma diagonal (i : I) (a l : F) (v : V) :
    P.form ((plane b d P).u (draw b i a v)) (l • b (.inl i)) = l*a*d i := by
  rw [paired,map_smul,smul_eq_mul,at_basis,if_pos rfl,mul_assoc]

end Split
#print axioms Split.second
#print axioms Split.diagonal
end MIPStar.GapFormal.ScalePrice.Incidence
