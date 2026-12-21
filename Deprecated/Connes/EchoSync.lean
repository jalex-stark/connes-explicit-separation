import Deprecated.Connes.EchoSyncBase
import Deprecated.Connes.Taper.LineCheck
import Deprecated.Connes.Twine.ShortCheck
import Deprecated.Connes.EchoClip
import Deprecated.Connes.SyncScore.Strong
import Deprecated.Connes.ThinRepeat.Commuting

/-! Declarations formerly in `Connes.EchoSync` that no main theorem uses. -/

/-! ECHO §8. The event strategy is synchronous on the whole union
of the questions. This includes all the original binary questions. -/
namespace MIPStar.Connes.Echo
open Square Trit Wire Clip
open Win hiding K size
noncomputable section

variable {n m w l : ℕ} [NeZero l] {c : Board n m} {p : Plan n w}
  {s : Scheme l w} {o : Fin l → Origin n m w}
  {G : Type} [Group G] {z : Fin m → K → G} {v : Fin n → I → G} {j : G}

open Twine Taper

theorem short_model : SyncScore.Model Short.game.toGame (BinaryScore.bits rfl) := by
  obtain ⟨G,_,⟨v⟩⟩ := Twine.solution
  exact model Short.honest Pins.valid v.base.nontrivial v.base.involution v.base.central
    (Frame.magic v) (Frame.fits v) _

end
end MIPStar.Connes.Echo
