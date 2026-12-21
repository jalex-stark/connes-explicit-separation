import Deprecated.Connes.Phase3Wing.GlazePaths
import Deprecated.Connes.Phase3Wing.GlazeRead
import Connes.Phase3Gap.PointTransport

namespace MIPStar.Connes.Phase3Wing.Glaze
open Phase3Small Square Crown Weft
open Phase3Small.Beam (setup gauge first Profile profile deep inner Fits)
noncomputable section
variable {r b n m l t N M : ℕ} {w : Mask} {C : ℝ}
    {o : Weft.Play l (m+t)} {c : Board n m} {s : Relay l (m+t)}
    {u : Layout n l t} {R : Ticket}

def Supported (w : Mask) (R : Ticket) (z : w.p.Centers) (h : Fits z) :=
  ∀ {d k : ℕ} {T : Rect d k} {δ : ℝ} {c : Double.Test}
    {s : Aligned w.p c T (88*δ)} (p : Profile s) (hd : 0 ≤ δ) (_ : Mask.Deep w s)
    (j : Orbit.Transfer (inner p hd z h)), Beam.Efficient j →
      Nonempty (Desk w R c j.state δ)

theorem of_standard (z : w.p.Centers) (paths : w.Paths z) (h : Fits z) :
    Supported w (standard (w:=w) z) z h := by
  intro _ _ _ _ _ _ p hd t j eff
  exact ⟨standard_desk p hd t z h j eff paths⟩

theorem of_spur (z : w.p.Centers) (paths : Spur.Paths w z) (h : Fits z) :
    Supported w (standard (w:=w) z) z h := by
  intro _ _ _ _ _ _ p hd t j eff
  exact ⟨spur_desk p hd t z h j eff paths⟩

theorem of_tilt (z : w.p.Centers) (paths : Tilt.Paths w z) (h : Fits z) :
    Supported w (tilted (w:=w) z) z h := by
  intro _ _ _ _ _ _ p hd t j eff
  exact ⟨tilt_desk p hd t z h j eff paths⟩

end
end MIPStar.Connes.Phase3Wing.Glaze
