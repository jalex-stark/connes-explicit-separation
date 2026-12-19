import Connes.Phase3Wing.RayTransport
import Connes.Phase3Wing.GlazeOffer
import Connes.Phase3Small.TiltBound

namespace MIPStar.Connes.Phase3Wing.Ray
open Phase3Small Square Crown Weft
open Phase3Small.Beam (setup inner Fits)
open Glaze
noncomputable section
variable {n m l t : ℕ} {w : Mask} {c : Board n m}

theorem glaze {s : Relay l (m+t)} {u : Layout n l t} {R : Ticket}
    {z : w.p.Centers} {h : Fits z}
    (sup : Supported w R z h) (layout : s.Valid w (u.board c))
    (paid : Checked R s u c) (valid : u.Valid c) :
    Offer w (s.board (u.board c)) c 102000 := by
  intro d k T δ v p hd deep ht he
  obtain ⟨j,hj⟩ := Beam.setup (Beam.inner p hd z h) ht (by linarith only [he,hd])
  obtain ⟨D⟩ := sup p hd deep j hj
  exact Glaze.restore_axis D layout paid valid j.norm

theorem tilted_offer {s : Relay l t} {o : Weft.Play l t} {a : ℝ}
    (z : w.p.Centers) (paths : Tilt.Paths w z) (h : Fits z)
    (rest : Beam.Tilted.Restores (w:=w) z (s.board o) c a) :
    Offer w (s.board o) c a := by
  intro d k T δ v p hd deep ht he
  obtain ⟨j,hj⟩ := Beam.setup (Beam.inner p hd z h) ht (by linarith only [he,hd])
  exact rest (Beam.Tilted.via_deliver p hd deep z paths h j hj) j.norm

#print axioms glaze
#print axioms tilted_offer
end
end MIPStar.Connes.Phase3Wing.Ray
