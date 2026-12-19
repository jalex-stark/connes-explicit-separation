import Connes.Phase3Wing.KnollSignal

namespace MIPStar.Connes.Phase3Wing.Knoll.Rook
open Phase3Small
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true group zero)
open Tide (plain pick part_tag part_sign change_order)
open Harbor (Rates hit alice bob)
open Dock (seen Aim)
open Tack (Job Exception Existing box game corr unchanged)
open Loft (LayoutOK)
open Fern (Seed comm_price)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {a₀ : Aim l m t} {j : Job l m t} {Z : Fin t → Seed m t} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
    (fmt : Dock.Format u c a₀) (ready : Ready (w:=w) τ r s u c a₀ j Z L)
    (valid : u.Valid c)

open Phase3Weft
include fmt ready valid
theorem moved_axis (i : Fin t) (y : Fin m) (hy : y ∈ c.choices (u.moved i).old)
    (bound : ¬(i=j.source ∧ y=j.column)) :
    let z := u.moved i
    loss (seen D a₀) z.first z.last T (bob D (Fin.castAdd t y)) (c.check z.old y) ≤ ((L:ℝ)*δ)^2 := by
  dsimp only
  by_cases target : i = a₀.row
  · subst i
    exact (special D a₀ ready.2.2.1 fmt y hy).trans
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) D.nonneg)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_trans (by decide : 359000 ≤ 363000) ready.2.2.2.2.2)) D.nonneg) _)
  obtain ⟨f',g',v,k,l'⟩ := ready.2.1 i target
  have eq : loss (seen D a₀) (u.moved i).first (u.moved i).last T
      (bob D (Fin.castAdd t y)) (c.check (u.moved i).old y) =
      loss (alice D) (u.moved i).first (u.moved i).last T
      (bob D (Fin.castAdd t y)) (c.check (u.moved i).old y) := by
    simp only [loss,readBit,seen,if_neg f',if_neg g']
  rw [eq]
  obtain ⟨o,e,p,z,touched⟩ := valid.rows i
  by_cases bad : ∃ a b, c.check (u.moved i).old y a b = false
  · obtain ⟨a,b,w⟩ := bad
    have t₂ := comm_price D i (Z i) v
    rcases touched _ _ (active o w) with q|q
    · have source : i ≠ j.source := by
        intro e'
        subst i
        have good := ready.2.2.2.2.1
        exact bound ⟨rfl, good.2.2.2.1 _ hy (q.trans good.2.2.1)⟩
      exact face_axis D y o p q (k source) w e t₂
    · rw [loss_comm]
      apply face_axis D y o z q l' w e.symm
      rw [← size_neg]
      simpa only [Phase3Weft.comm,delta,neg_sub,size] using t₂
  · have yes (a b : I) : c.check (u.moved i).old y a b = true :=
      by cases e' : c.check (u.moved i).old y a b with
         | true => rfl
         | false => exact False.elim (bad ⟨a,b,e'⟩)
    simp only [loss,yes,if_true,sum_const_zero]
    exact sq_nonneg _

#print axioms moved_axis
end
end MIPStar.Connes.Phase3Wing.Knoll.Rook

namespace MIPStar.Connes.Phase3Wing.Knoll.Rook
open Phase3Small
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true group zero)
open Tide (plain pick part_tag part_sign change_order)
open Harbor (Rates hit alice bob)
open Dock (seen Aim)
open Tack (Job Exception Existing box game corr unchanged)
open Loft (LayoutOK)
open Fern (Seed comm_price)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {a₀ : Aim l m t} {j : Job l m t} {Z : Fin t → Seed m t} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
    (fmt : Dock.Format u c a₀) (ready : Ready (w:=w) τ r s u c a₀ j Z L)
    (valid : u.Valid c)

open Phase3Weft
include fmt ready valid
theorem raw (x : Fin l ⊕ Fin t) (witness : u.restore (u.source x) = x) (y : Fin m) (v : y ∈ c.choices (u.source x))
    (bound : ¬(Exception j x ∧ y=j.column)) :
    (∑ a, ∑ b, if c.check (u.source x) y a b then 0 else
      entry u (seen D a₀) x a T (((bob D) (Fin.castAdd t y)).P b))
        ≤ ((L:ℝ)*δ)^2 := by
  cases x with
  | inr i => exact moved_axis D fmt ready valid i y v fun h => bound ⟨Or.inr (congrArg _ h.1),h.2⟩
  | inl x =>
    have h : Existing (w:=w) τ r s u c L x y :=
      (of_decide_eq_true (List.all_eq_true.mp (ready.1 x witness).2 y v))
        (fun z => bound ⟨Or.inl (congrArg _ z.1),z.2⟩)
    refine le_trans ?_ (Harbor.unchanged D x _ h.1 h.2)
    refine le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
    rw [u.compare c _ _ v]
    simp only [Layout.source, Sum.elim_inl]
    split
    · rfl
    · simp only [entry,operator,flipped,Sum.elim_inl,seen,if_neg (ready.1 x witness).1]
      let Z := size ((D.a (s.p.x x)).P a*T*(D.b (s.p.y (Fin.castAdd t y))).P b)
      change (Z^2+Z^2)/2 = Z^2
      ring

theorem price_axis (x : Fin l ⊕ Fin t) (witness : u.restore (u.source x) = x)
    (y : Fin m) (v : y ∈ c.choices (u.source x)) :
    (∑ a, ∑ b, if c.check (u.source x) y a b then 0 else
      entry u (seen D a₀) x a T (box j (bob D) y b)) ≤ ((L:ℝ)*δ)^2 := by
  by_cases yes : y = j.column
  · subst y
    have z := ready.2.2.2.2.1.2.2.2.2 (u.source x) v
    rw [witness] at z
    rcases z with ⟨e,h⟩|⟨e,h⟩
    · exact signal_loss D ready x e _ h
    · rw [unchanged j _ h _ _ _]
      exact raw D fmt ready valid x witness _ v fun a => e a.1
  · simp only [Tack.box,if_neg yes]
    exact raw D fmt ready valid x witness _ v fun a => yes a.2

include D in
theorem restore_axis (ht : size T = 1) :
    ∃ (D' K : ℕ) (Y : Rect D' K), size Y = 1 ∧ Nonempty (Attempt c Y (2*(L:ℝ)*δ)) := by
  let q := unrestricted (u.board c) (seen D a₀) (bob D) T
  obtain ⟨d',k',_,_,Y,P,Q,e,hp,hq,hr⟩ := Dilate.rectangular (game j valid q ht)
  have pos := D.nonneg
  refine ⟨d',k',Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y hxy a b mask _ good
  rw [show 2*(L:ℝ)*δ/2 = (L:ℝ)*δ by ring]
  apply Square.restricted _ (by positivity) a b mask good
  have z := price_axis D fmt ready valid (u.restore x) (by rw [valid.covers]) y (by rw [valid.covers]; exact hxy)
  rw [valid.covers] at z
  apply le_trans _ z
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_)
  split
  · rfl
  · exact (hr x y i v).trans (corr j valid q ht x y i v)

#print axioms restore_axis
end
end MIPStar.Connes.Phase3Wing.Knoll.Rook
