import Connes.Move.Interface
import Deprecated.Connes.CrownReady

/-! Declarations formerly in `Connes.Move.Interface` that no main theorem uses. -/

/-! The input and padded dimensions for FINITE2.md §7. -/
namespace MIPStar.Connes.Move

open Matrix AltPort
noncomputable section

instance size_neZero (d : ℕ) [NeZero d] : NeZero (size d) :=
  ⟨(Nat.add_pos_left (NeZero.pos d) _).ne'⟩

end
end MIPStar.Connes.Move
