import Connes.Dinur.BridgePath.Labels
import Deprecated.Connes.Dinur.BridgePath.Geometry

/-! Declarations formerly in `Connes.Dinur.BridgePath.Labels` that no main theorem uses. -/

/-! A common coordinate space for all four labels of a binary injection.
Write q=Jᵀv. Replacing q by a target value changes only the two split
coordinates of v, and preserves its component in the kernel of Jᵀ. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath

variable {U : Type} [AddCommGroup U] {H : Twist U} {x y : U}

namespace Plane
variable (C : Plane H x y)

include C in
theorem combine_injective : Function.Injective (combine x y) := by
  intro a b h
  have he := congrArg (fun z => H.bit z C.p) h
  have hf := congrArg (fun z => H.bit z C.q) h
  simp only [H.bit_combine, C.first, C.second, Four.dot, Four.E, Four.F,
    Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_xor] at he hf
  exact Prod.ext he hf

/-- The chart has no hidden multiplicities, even for the zero label. -/
theorem injective (t : Four) : Function.Injective (fun v => (C.left v, C.right t v)) := by
  intro v w h
  have hp := C.combine_injective (congrArg Prod.fst h)
  have hr : C.right t v = C.right t w := congrArg Prod.snd h
  calc
    v = C.move (C.right t v) (H.proj x y v) := (C.restore v _).symm
    _ = C.move (C.right t w) (H.proj x y w) := by rw [hr, hp]
    _ = w := C.restore w _

/-- The image is exactly the prescribed space S. -/
theorem mem_range_iff (t : Four) (u w : U) :
    (∃ v, C.left v = u ∧ C.right t v = w) ↔
    ∃ q, combine x y q = u ∧ H.proj x y w = Four.twist t q := by
  constructor
  · rintro ⟨v,rfl,rfl⟩
    exact ⟨H.proj x y v,rfl,C.proj_right t v⟩
  · rintro ⟨q,rfl,hq⟩
    refine ⟨C.move w q, ?_, ?_⟩
    · rw [C.left_apply, C.proj_move]
    · rw [C.right_apply, C.proj_move, ← hq, C.restore]

theorem retained (v : U) : H.proj x y v ≠ Four.O ↔ C.left v ≠ 0 := by
  have h0 : combine x y Four.O = 0 := by simp [combine, Four.O]
  rw [C.left_apply, ← h0]
  exact C.combine_injective.ne_iff.symm

end Plane
end MIPStar.Connes.Dinur.BridgePath
