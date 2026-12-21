import Connes.Move.Locate
import Connes.Move.Regular
import Connes.GyzInterface

/-! FINITE2 §§7–8 with a 2^-39 reconstruction tolerance.
The error in energy has a separate, smaller tolerance. -/
namespace MIPStar.Connes.Relax

open Matrix AltPort
noncomputable section

/-- Spare dimension shared by the two finite algebras. -/
def extra (d : ℕ) := d / 2^43

/-- The actual dimension of the two regular tuples. -/
def size (d : ℕ) := d + extra d

instance size_neZero (d : ℕ) [NeZero d] : NeZero (size d) :=
  ⟨(Nat.add_pos_left (NeZero.pos d) _).ne'⟩

end
end MIPStar.Connes.Relax
