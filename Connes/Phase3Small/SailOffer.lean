import Connes.Phase3Small.SailLoss

/-! A single joint dilation suffices for all three restored rows. -/
namespace MIPStar.Connes.Phase3Small.Sail
open Square Weft
open Twig (page Safe reduced Fine)
open Harbor (Rates)
open Braid.Frame (table)
noncomputable section
variable {l t h k : ℕ} {T : Rect h k} {δ : ℝ}

theorem rebuild (s : Attempt page T δ) (p : Safe s) (ht : size T = 1) :
    ∃ (d' k' : ℕ) (Y : Rect d' k'), size Y = 1 ∧ Nonempty (Attempt table Y (6416*δ)) := by
  obtain ⟨d',k',Y,X,Q,e,h⟩ := Birch.layer (answer s) s.Q (complete s) ht
  rw [show 6416*δ = 8*(802*δ) by ring]
  refine ⟨_,_,Y,e,⟨Birch.certify table X Q (by linarith only [s.pos]) ?_⟩⟩
  intro x y w a b z
  rw [h]
  exact cost s x y a b p w z

variable {w : Mask} {τ : Bool} {r : w.p.Centers} {s : Relay l (31+t)} {u : Layout 51 l t}
  {d : Canopy.Design l 31 t} {Z : Fin t → Fern.Seed 31 t} {L : ℕ}
  (D : Rates (w:=w) τ r (s.board (u.board table)) T δ)
  (drives : Canopy.Drives (reduced D) L)
  (ready : Canopy.Ready (w:=w) τ r s u page d Z L)
  (valid : u.Valid page) (fine : Fine (w:=w) τ r s u d L)
include drives ready valid fine

theorem offer (ht : size T = 1) :
    ∃ (d' k' : ℕ) (Y : Rect d' k'), size Y = 1 ∧
      Nonempty (Attempt table Y (6416*(2*(L:ℝ)*δ))) := by
  obtain ⟨d',k',Y,e,p,safe⟩ := Twig.start D drives ready valid fine ht
  exact rebuild p safe e

#print axioms rebuild
#print axioms offer
end
end MIPStar.Connes.Phase3Small.Sail
