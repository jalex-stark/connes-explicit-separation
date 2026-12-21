import Connes.DuoEncode
import Deprecated.Connes.DuoRules

/-! Declarations formerly in `Connes.DuoEncode` that no main theorem uses. -/

/-! DUO §6. Pack four possibly different answer sets into one
alphabet using consecutive intervals. -/
namespace MIPStar.Connes.Duo
open Square

namespace Book
variable {α : Type} {n k : ℕ} (b : Book α n)

def space (x : J) (a : I) :=
  if b.on (x,a) then
    if b.thin (x,a) then 4*b.count (x,a)+1 else 3*b.count (x,a)+16
  else 1
def Fits (k : ℕ) := ∀ x, width (b.space x) ≤ k
instance (k : ℕ) : Decidable (b.Fits k) := by unfold Fits; infer_instance

end Book
end MIPStar.Connes.Duo
