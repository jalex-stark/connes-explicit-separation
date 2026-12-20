import Connes.GapFormal.RimCoset

/-! costincidence.tex. Averaging the complement kills exterior frequencies. -/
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

/-- Membership in the span of the active basis vectors (sec:incidence). -/
def Inside [Fintype I] (x : V) := ∃ g : I → F, ∑ i, g i • b (.inl i) = x

/-- Scaled functional on the complementary component (sec:incidence). -/
def rest (x : V) (a : F) : Dual F V := a • (((top b d).flip x).comp (tail b))

variable [Fintype I] [Fintype J]

/-- An exterior frequency gives a nonzero functional on the complement (sec:incidence). -/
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

/-- Averaging the complement annihilates the exterior phase (sec:incidence). -/
lemma outside (i : I) (x : V) {a : F} (ha : a ≠ 0) (hx : ¬Inside b x) :
    (U V).E (fun v => phase (top b d (draw b i a v) x)) = 0 := by
  have e (v : V) : top b d (draw b i a v) x =
      a * top b d (b (.inl i)) x - rest b d x a v := by
    simp only [draw,map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,
      smul_eq_mul,rest,LinearMap.flip_apply,LinearMap.comp_apply,CharTwo.sub_eq_add,mul_add]
  simp only [e,phase_sub,Draw.E,Draw.uniform,← mul_sum,phase_sum,
    BridgeFourier.bit_false (nonzero b d x ha hx),mul_zero]

end Split
#print axioms Split.outside
end MIPStar.GapFormal.ScalePrice.Incidence
