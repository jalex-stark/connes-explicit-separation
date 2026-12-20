import Connes.GapFormal.CircuitArrayInput

/-! costpacked.tex. One raw cell per bit with idempotence as the legality equation. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

variable {a b c : Bank F X} {f g : X → F}
open First (Bit Frame Root binary)
open Feed (Bits)
variable [Algebra (ZMod 2) F] {e : Frame F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

namespace Input

/-- An idempotent field element is exactly an embedded binary value (sec:packed). -/
lemma idempotent (x : F) : x^2-x = 0 ↔ ∃ b : Bit, x = ↑₂ b := by
  rw [pow_two,← mul_sub_one,mul_eq_zero,sub_eq_zero]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨0,(map_zero _).symm⟩
    · exact ⟨1,(map_one _).symm⟩
  rintro ⟨b,rfl⟩
  rcases binary b with k|k <;> simp [k]

/-- Store each bit of a field input in a separate cell (sec:packed). -/
def bits (e : Frame F) : Input F F 18 where
  bank := ⟨Fin 18,fun x i => ↑₂ (e.equivFun x i)⟩
  count := (Fintype.card_fin 18).le
  legal := by
    let t : Rules F (Fin 18) (Fin 18) := {
      err := fun i _ z => z i ^ 2 - z i
      safe := fun i _ => (Formula.power i 2).sub (Formula.entry i) }
    refine ⟨t,fun z => ?_⟩
    constructor
    · intro h
      choose b k using fun i => (idempotent (z i)).mp (h i 0)
      refine ⟨e.equivFun.symm b,funext fun i => ?_⟩
      change z i = ↑₂ (e.equivFun _ i)
      rw [LinearEquiv.apply_symm_apply,k]
    · rintro ⟨x,rfl⟩ i _
      exact (idempotent _).mpr ⟨e.equivFun x i,rfl⟩

/-- The binary layout exposes every basis coordinate (sec:packed). -/
lemma unpacked (h : (bits e).Has a f) : Unpacked e a f :=
  fun i => (Seen.read ((bits e).bank.pull f) i).mono h

end Input
#print axioms Input.bits
#print axioms Input.unpacked
end MIPStar.GapFormal.ScalePrice.Circuit
