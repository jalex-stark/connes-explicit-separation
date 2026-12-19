import Connes.Phase3Wing.GlazePaths
import Connes.Phase3Wing.GlazeRead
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

theorem offer {z : w.p.Centers} {h : Fits z}
    (sup : Supported w R z h) (layout : s.Valid w (u.board c))
    (paid : Checked R s u c) (valid : u.Valid c) :
    Phase3Gap.Point.Offer w (s.board (u.board c)) c 102000 := by
  intro d k T δ v t' e ht p
  obtain ⟨r₀⟩ := Sector.peak v.rates
  obtain ⟨a,ha⟩ := setup (gauge v r₀) ht (by
    linarith only [p,v.pos,Sector.shift_le v r₀ e])
  let y := first v r₀ e a
  have m' : Profile y := profile v r₀ e a ha
  obtain ⟨j,hj⟩ := setup (inner m' v.pos z h) a.norm (by linarith only [p,v.pos])
  obtain ⟨D⟩ := sup m' v.pos (deep t' r₀ e a) j hj
  exact restore_axis D layout paid valid j.norm

theorem close [NeZero N] [NeZero M] {e : Relay.Code N M} {z : w.p.Centers} {h : Fits z}
    (sup : Supported w R z h) (layout : s.Valid w (u.board c))
    (paid : Checked R s u c) (valid : u.Valid c)
    (read : Phase3Gap.Point.Reading c C) (hc : 9 ≤ C)
    (hb : 9*(102000*C)^2 ≤ (2:ℝ)^b) (no : ¬ Phase3Gap.Point.Witness (tiny r))
    (win : (Relay.Code.game w s e (u.board c)).coValue = 1) :
    Duo.Result (Relay.Code.game w s e (u.board c)) N M (2*r+b) :=
  Phase3Gap.Point.code (w:=w) (s:=s) (e:=e) (o:=u.board c)
    (offer sup layout paid valid) read (by linarith only [hc]) hb no win

#print axioms close
end
end MIPStar.Connes.Phase3Wing.Glaze
