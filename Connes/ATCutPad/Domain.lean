module

public import Connes.Move.Main

@[expose] public section
/-! The common padding in Relax, with floor(d/2²⁸) spare coordinates. -/
namespace MIPStar.Connes.ATCutPad

open Matrix ThomGame.Analysis
noncomputable section

/-- Spare dimension shared by the two finite algebras. -/
def extra (d : ℕ) := d / 2^28

/-- The actual dimension of the two regular tuples. -/
def size (d : ℕ) := d + extra d

instance size_neZero (d : ℕ) [NeZero d] : NeZero (size d) :=
  ⟨(Nat.add_pos_left (NeZero.pos d) _).ne'⟩

end
end MIPStar.Connes.ATCutPad
