import Connes.Sync.Raw
import Deprecated.Connes.Sync.Mirror
import Deprecated.Connes.TritGame
import Deprecated.Connes.Sync.Four
import Deprecated.Connes.TritViews

/-! Declarations formerly in `Connes.Sync.Raw` that no main theorem uses. -/

/-! Both members of the commuting strategy measure the same signed
four-way views on the state of the regular representation. -/
namespace MIPStar.Connes.Sync

open Square Trit
open Win hiding K size
noncomputable section

variable {n m : ℕ} {c : Board n m} {G : Type} [Group G] {j : G}
  {z : Fin m → K → G} {v : Fin n → I → G}

theorem pos_sum (c : Board n m) : 0 < n+m := by
  have h := (c.X 0).isLt
  omega

end
end MIPStar.Connes.Sync
