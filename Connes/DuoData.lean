module

public import Connes.DuoSmall
public import Connes.DuoRules

@[expose] public section
/-! DUO §7. Compact literals for the deployment and its inverse map.
All indices of the board and the sites start at zero. -/
namespace MIPStar.Connes.Duo
open Square

def site (i : ℕ) : Site := (⟨i/4%3,Nat.mod_lt _ (by decide)⟩,symbol i)

def number (u : Site) := u.1.val*4 + u.2.val

def make {α : Type} {n : ℕ} [NeZero n] (decode : ℕ → K → α)
    (roles : List ℕ) (questions : List (List (Fin n))) : Book α n where
  on u := decide (roles.getD (number u) 0 ≠ 0)
  role u := decode (roles.getD (number u) 0)
  count u := (questions.getD (number u) []).length
  get u i := (questions.getD (number u) []).getD i.val 0

end MIPStar.Connes.Duo
