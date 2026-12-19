import Connes.Phase3Small.FernDual
import Connes.Phase3Small.FernCheck
import Connes.Phase3Gap.Fork

namespace MIPStar.Connes.Phase3Small.Fern
open Square Matrix Finset Weft AltPort
open Tide (slim slim_proj)
open Harbor (Rates hit cost matchCost hitCost alice bob)
open Loft (Origin rawA rawB rawH)
open Phase3Weft (comm)
noncomputable section
variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers} {s : Relay l (m+t)}
   {u : Layout n l t} {c : Board n m}
   {T : Rect d k} {δ : ℝ}
   (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem both (Q : Obs k) (p : Bool) :
    IsStarProjection (part Q 0 p*part Q 1 true) := by
  have h := part_comm Q 0 1 p true
  have f := part_proj Q 0 p
  have g := part_proj Q 1 true
  constructor
  · change _ * _ = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (part Q 1 true),← h,Matrix.mul_assoc _ (part Q 1 true),
      g.1,← Matrix.mul_assoc,f.1]
  · change (_*_)ᴴ = _
    rw [conjTranspose_mul,g.isSelfAdjoint.isHermitian.eq,f.isSelfAdjoint.isHermitian.eq,h]

theorem run (x : Fin l) (i : J) (z : Path m) (e : Cross (w:=w) s u c x i z) :
    ∃ W : U k, Step (2*((bill (w:=w) τ r s x z : ℝ)/2000*δ)) T T
      (Clip.reflect ((slim (alice D x) i).proj true)) W := by
  have f := Ivy.cut D _ _ _ _ e.1
  have g := Ivy.cut D _ _ _ _ e.2.1
  dsimp only at f g
  rw [← Matrix.mul_assoc,Matrix.mul_assoc T] at f g
  have h := Phase3Gap.Fork.combined ((slim (alice D x) i).proj true) (both _ _) (both _ _)
     (across D _ _ _ e) f g
  exact ⟨_,h.mono (by unfold bill; push_cast; ring_nf; exact le_rfl)⟩

set_option maxHeartbeats 2400000
theorem comm_price (i : Fin t) (row : Seed m t) (e : Valid (w:=w) τ r s u c i row) :
    let f := (u.moved i).first
    let g := (u.moved i).last
    size (comm (alice D f.index) (alice D g.index) f.axis g.axis T)^2 ≤
      (Loft.charge (w:=w) τ r s u i (credit i row) : ℝ)/2000^2*δ^2 := by
  cases row with
  | inl j => exact Loft.comm_price D i j e
  | inr pq =>
    rcases pq with ⟨p,z⟩
    change Proven (w:=w) τ r s u c i p z at e
    obtain ⟨q,a⟩ := run D _ _ _ e.1
    have b := Harbor.same D _ _ _ _ e.2.1
    have h := Loft.second D _ _ _ _ _ e.2.2.1
    rw [← slim_proj,← slim_proj] at b
    let C := bill (w:=w) τ r s (u.moved i).first.index p
    let B := rawB (w:=w) τ r s u i z
    let H := rawH (w:=w) τ r s u i z
    have k : ((C:ℝ)+200*B+283*H)^2 + ((C:ℝ)+200*B+283*H+C+200*B)^2 ≤
          (200*(rawA (w:=w) τ r s u i z:ℝ)+200*B+z.price)^2 := by exact_mod_cast e.2.2.2
    have l := comm_bound _ _ ((slim (alice D (u.moved i).first.index)
       (u.moved i).last.axis).proj true) ((slim (bob D (Fin.castAdd t z.last))
       z.lastAxis).proj true) a b h
    simp only [slim_proj] at l
    apply l.trans
    simp only [Loft.charge,credit]
    push_cast
    unfold C B H rawA rawB rawH at *
    linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg δ)]

#print axioms run
#print axioms comm_price
end
end MIPStar.Connes.Phase3Small.Fern
