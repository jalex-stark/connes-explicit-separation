module

public import Connes.DuoRules

@[expose] public section
/-! DUO §6. For the first n addresses keep all four letters.
For every other address one codeword suffices. -/
namespace MIPStar.Connes.Duo
open Square

def symbol (v : ℕ) : I := ⟨v%4,Nat.mod_lt _ (by decide)⟩

theorem sym_eq (a : I) {v : ℕ} (e : v%4 = a.val) : symbol v = a := Fin.ext e

end MIPStar.Connes.Duo
