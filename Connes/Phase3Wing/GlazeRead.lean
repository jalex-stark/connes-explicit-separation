import Connes.Phase3Wing.GlazeMoved

namespace MIPStar.Connes.Phase3Wing.Glaze
open Square Matrix Finset Weft AltPort Phase3Small
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true same group zero)
open Tide (plain pick part_tag part_sign direct change_order)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {R : Ticket}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Desk w R (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Checked R s u c)
    (valid : u.Valid c)

open Phase3Weft
include h ready valid
theorem price_axis (x : Fin l ⊕ Fin t) (y : Fin m) (v : y ∈ c.choices (u.source x)) :
    (∑ a, ∑ b, if c.check (u.source x) y a b then 0 else
      entry u (alice D) x a T (((bob D) (Fin.castAdd t y)).P b))
        ≤ (51000*δ)^2 := by
  cases x with
  | inr i => exact moved_axis D h ready valid i y
  | inl x =>
    have paid := of_decide_eq_true (List.all_eq_true.mp (ready.1 x) y v)
    have same : (u.board c).check x (Fin.castAdd t y) = c.check (u.origin x) y :=
      funext fun _ => funext fun _ => u.compare c x y v _ _
    rw [← same] at paid
    refine le_trans ?_ (unchanged D h x _ (u.known c _ y v) paid)
    refine le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
    rw [u.compare c _ _ v]
    simp only [Layout.source, Sum.elim_inl]
    split
    · rfl
    · let Z := size ((D.a (s.p.x x)).P a*T*(D.b (s.p.y (Fin.castAdd t y))).P b)
      change (Z^2+Z^2)/2 = Z^2
      ring

include D in
theorem restore_axis (ht : size T = 1) :
    ∃ (D' K : ℕ) (Y : Rect D' K), size Y = 1 ∧ Nonempty (Attempt c Y (102000*δ)) := by
  let q := unrestricted (u.board c) (alice D) (bob D) T
  obtain ⟨d',k',_,_,Y,P,Q,e,hp,hq,hr⟩ := Dilate.rectangular (balanced valid q ht)
  have pos := D.nonneg
  refine ⟨d',k',Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y hxy a b mask _ good
  rw [show 102000*δ/2 = 51000*δ by ring]
  apply Square.restricted _ (by positivity) a b mask good
  have z := price_axis D h ready valid (u.restore x) y (by rw [valid.covers]; exact hxy)
  rw [valid.covers] at z
  apply le_trans _ z
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  split
  · rfl
  · exact (hr x y i j).trans (balanced_corr valid q ht x y i j)

#print axioms restore_axis
end
end MIPStar.Connes.Phase3Wing.Glaze
