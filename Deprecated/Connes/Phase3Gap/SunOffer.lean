import Deprecated.Connes.Phase3Gap.SunOfferBase
import Deprecated.Connes.Phase3Gap.DeskGame
import Deprecated.Connes.Phase3Small.SpurBound
import Deprecated.Connes.Phase3Wing.GlazeOffer
import Deprecated.Connes.Phase3Wing.RayTransport

/-! Declarations formerly in `Connes.Phase3Gap.SunOffer` that no main theorem uses. -/

/-! Use the improved first transport for both a complete
report and the partial reports with the three-edge paths. -/
open MIPStar.Connes.Phase3Small
open MIPStar.Connes.Phase3Small.Beam (setup gauge first Profile profile deep)
namespace MIPStar.Connes.Phase3Gap.DPrice
open Square Crown Weft
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

theorem sun
    (z : w.p.Centers) (paths : w.Paths z) (h : Fits z)
    (rest : Restores (w:=w) z (s.board o) c a)
    : Phase3Wing.Ray.Offer w (s.board o) c a := by
  intro d k T δ v p hd deep ht he
  obtain ⟨j,hj⟩ := setup (inner p hd z h) ht (by linarith only [he,hd])
  exact rest (deliver p hd deep z paths h j hj) j.norm

end
end MIPStar.Connes.Phase3Gap.DPrice
open MIPStar.Connes.Phase3Small
namespace MIPStar.Connes.Phase3Small.Beam
open Square Crown Weft
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

end
end MIPStar.Connes.Phase3Small.Beam
