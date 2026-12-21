import Connes.DuoSmall
import Connes.DuoRules

/-! DUO §7. Compact literals for the deployment and its inverse map.
All indices of the board and the sites start at zero. -/
namespace MIPStar.Connes.Duo
open Square

def site (i : ℕ) : Site := (⟨i/4%3,Nat.mod_lt _ (by decide)⟩,symbol i)

def number (u : Site) := u.1.val*4 + u.2.val

end MIPStar.Connes.Duo
