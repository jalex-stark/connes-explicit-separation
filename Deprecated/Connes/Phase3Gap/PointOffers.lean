import Deprecated.Connes.Phase3Gap.PointTransport
import Deprecated.Connes.Phase3Gap.DeskGame
import Deprecated.Connes.Phase3Small.SpurBound
import Deprecated.Connes.Phase3Small.TiltBound

/-! Four kinds of paths to the same Braid comparison. -/
open MIPStar.Connes.Phase3Small
namespace MIPStar.Connes.Phase3Small.Beam
open Square Crown Weft
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

theorem standard_offer
    (z : w.p.Centers) (paths : w.Paths z) (h : Fits z)
    (rest : Restores (w:=w) z (s.board o) c a)
    : Phase3Gap.Point.Offer w (s.board o) c a := by
  intro d k T δ v t' e ht p
  obtain ⟨r₀⟩ := Sector.peak v.rates
  obtain ⟨u,hu⟩ := setup (gauge v r₀) ht (by
    linarith only [p,v.pos,Sector.shift_le v r₀ e])
  let y := first v r₀ e u
  have m' : Profile y := profile v r₀ e u hu
  obtain ⟨j,hj⟩ := setup (inner m' v.pos z h) u.norm (by linarith only [p,v.pos])
  exact rest (deliver m' v.pos (deep t' r₀ e u) z paths h j hj) j.norm

#print axioms standard_offer
end
end MIPStar.Connes.Phase3Small.Beam
open MIPStar.Connes.Phase3Small
namespace MIPStar.Connes.Phase3Small.Beam
open Square Crown Weft
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

theorem via_offer
    (z : w.p.Centers) (paths : Spur.Paths w z) (h : Fits z)
    (rest : Restores (w:=w) z (s.board o) c a)
    : Phase3Gap.Point.Offer w (s.board o) c a := by
  intro d k T δ v t' e ht p
  obtain ⟨r₀⟩ := Sector.peak v.rates
  obtain ⟨u,hu⟩ := setup (gauge v r₀) ht (by
    linarith only [p,v.pos,Sector.shift_le v r₀ e])
  let y := first v r₀ e u
  have m' : Profile y := profile v r₀ e u hu
  obtain ⟨j,hj⟩ := setup (inner m' v.pos z h) u.norm (by linarith only [p,v.pos])
  exact rest (via_deliver m' v.pos (deep t' r₀ e u) z paths h j hj) j.norm

#print axioms via_offer
end
end MIPStar.Connes.Phase3Small.Beam
open MIPStar.Connes.Phase3Small
namespace MIPStar.Connes.Phase3Small.Beam.Tilted
open Square Crown Weft
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

theorem tilted_offer
    (z : w.p.Centers) (paths : Tilt.Paths w z) (h : Fits z)
    (rest : Restores (w:=w) z (s.board o) c a)
    : Phase3Gap.Point.Offer w (s.board o) c a := by
  intro d k T δ v t' e ht p
  obtain ⟨r₀⟩ := Sector.peak v.rates
  obtain ⟨u,hu⟩ := setup (gauge v r₀) ht (by
    linarith only [p,v.pos,Sector.shift_le v r₀ e])
  let y := first v r₀ e u
  have m' : Profile y := profile v r₀ e u hu
  obtain ⟨j,hj⟩ := setup (inner m' v.pos z h) u.norm (by linarith only [p,v.pos])
  exact rest (via_deliver m' v.pos (deep t' r₀ e u) z paths h j hj) j.norm

#print axioms tilted_offer
end
end MIPStar.Connes.Phase3Small.Beam.Tilted
open MIPStar.Connes.Phase3Small
open MIPStar.Connes.Phase3Small.Beam (setup gauge first Profile profile deep)
namespace MIPStar.Connes.Phase3Gap.DPrice
open Square Crown Weft
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

theorem desk_offer
    (z : w.p.Centers) (paths : w.Paths z) (h : Fits z)
    (rest : Restores (w:=w) z (s.board o) c a)
    : Phase3Gap.Point.Offer w (s.board o) c a := by
  intro d k T δ v t' e ht p
  obtain ⟨r₀⟩ := Sector.peak v.rates
  obtain ⟨u,hu⟩ := setup (gauge v r₀) ht (by
    linarith only [p,v.pos,Sector.shift_le v r₀ e])
  let y := first v r₀ e u
  have m' : Profile y := profile v r₀ e u hu
  obtain ⟨j,hj⟩ := setup (inner m' v.pos z h) u.norm (by linarith only [p,v.pos])
  exact rest (deliver m' v.pos (deep t' r₀ e u) z paths h j hj) j.norm

#print axioms desk_offer
end
end MIPStar.Connes.Phase3Gap.DPrice
