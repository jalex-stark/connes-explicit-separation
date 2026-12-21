import Deprecated.Connes.Phase3Small.TwigOfferBase
import Deprecated.Connes.Phase3Small.CrewDirect

/-! Supply the clipped game and the six side conditions with one and
the same dilated measurement. -/
namespace MIPStar.Connes.Phase3Small.Crew
open Square Matrix Finset Weft Phase3Weft AltPort
open Harbor (Rates)
open Braid.Frame (table)
noncomputable section
variable {l t h k : ℕ} {T : Rect h k} {δ : ℝ}
variable {G : Gates} (F : Frame G) {w : Mask} {τ : Bool} {r : w.p.Centers} {s : Relay l (31+t)} {u : Layout 51 l t}
  {d : Canopy.Design l 31 t} {Z : Fin t → Fern.Seed 31 t} {L : ℕ}
  (D : Rates (w:=w) τ r (s.board (u.board table)) T δ)
  (drives : Canopy.Drives (reduced D F) L)
  (ready : Canopy.Ready (w:=w) τ r s u (page G) d Z L)
  (valid : u.Valid (page G)) (fine : Fine G (w:=w) τ r s u d L)
include drives ready valid fine
set_option maxHeartbeats 2000000 in
theorem start (ht : size T = 1) :
    ∃ (d' k' : ℕ) (Y : Rect d' k'), size Y = 1 ∧
      ∃ p : Attempt (page G) Y (2*(L:ℝ)*δ), Safe p := by
  obtain ⟨d',k',_,_,Y,P,Q,e,hp,hq,hr⟩ := Dilate.rectangular (Canopy.game (reduced D F) d valid ht)
  let P' : Fin 51 → Obs d' := fun x => ⟨P x,hp x⟩
  let Q' : Fin 31 → Obs k' := fun y => ⟨Q y,hq y⟩
  have pos := D.nonneg
  have bnd (x y) (hxy : y ∈ (page G).choices x) :
      Energy.Budget Y (P' x) (Q' y) ((page G).check x y) ((L:ℝ)*δ) := by
    have g : Canopy.Edge (w:=w) τ r s u (page G) d Z L (u.restore x) y :=
      of_decide_eq_true (List.all_eq_true.mp (ready.2.2.2.2.2 x) y hxy)
    have z := Canopy.price_axis (reduced D F) drives ready valid (u.restore x)
      (by rw [valid.covers]) y (by rw [valid.covers]; exact hxy) g
    rw [valid.covers] at z
    apply le_trans _ z
    refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_)
    split
    · rfl
    · exact (hr x y i v).trans (Canopy.corr (reduced D F) d valid ht x y i v)
  let p : Attempt (page G) Y (2*(L:ℝ)*δ) :=
    ⟨P',Q',by positivity,by
      intro x y hxy a b mask _ good
      rw [show 2*(L:ℝ)*δ/2 = (L:ℝ)*δ by ring]
      exact Square.restricted (bnd _ _ hxy) (by positivity) a b mask good⟩
  refine ⟨d',k',Y,e,p,?_⟩
  intro x y hxy a b z good
  unfold visible at good
  change size ((P' x).P a*Y*(Q' y).P b) ≤ _
  apply le_trans _ (show (L:ℝ)*δ ≤ 2*(L:ℝ)*δ by
    linarith only [show 0 ≤ (L:ℝ)*δ by positivity])
  cases g : spare G x y with
  | false =>
    obtain ⟨h,k⟩ := passage G x y hxy g
    exact Twig.coord (bnd x y h) (by positivity) ((k a b).trans z)
  | true =>
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
    have eq := (hr x y a b).trans (Canopy.corr (reduced D F) d valid ht x y a b)
    exact eq.le.trans (direct F D (fine _ _ hxy g) z (good.resolve_left (by simp [g])))

end
end MIPStar.Connes.Phase3Small.Crew
