import Connes.Phase3Wing.KnollRookCheck

/-! Only eight of the sixteen possible answer pairs in the reconstructed
column carry the rejected parity. Use the pointwise bound only there. -/
namespace MIPStar.Connes.Phase3Wing.Knoll.Rook
open Phase3Small Square Matrix AltPort Finset Weft Phase3Weft
open Win (sign)
open Harbor (Rates bob)
open Fern (Seed)
open Dock (Aim seen)
open Tack (Job Exception Existing box)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {a₀ : Aim l m t} {j : Job l m t} {Z : Fin t → Seed m t} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
    (ready : Ready (w:=w) τ r s u c a₀ j Z L)

include ready
theorem coarse : Tack.Ready (w:=w) τ r s u c a₀ j Z (2*L) := by
  refine ⟨?_,?_,ready.2.2.1,ready.2.2.2.1,ready.2.2.2.2.1,?_⟩
  · intro x hx
    refine ⟨(ready.1 x hx).1,List.all_eq_true.mpr ?_⟩
    intro y hy
    apply decide_eq_true
    intro bound
    have h : Existing (w:=w) τ r s u c L x y :=
      (of_decide_eq_true (List.all_eq_true.mp (ready.1 x hx).2 y hy)) bound
    exact ⟨h.1,h.2.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · intro i hi
    obtain ⟨x,y,v,l,g⟩ := ready.2.1 i hi
    exact ⟨x,y,v,fun t => relax (l t),relax g⟩
  · have h := ready.2.2.2.2.2
    omega

theorem signal_loss (x : Fin l ⊕ Fin t) (e : Exception j x) (V : I → I → Bool)
    (z : ∀ a b, V a b = false → sign a 1 = !sign b 1) :
    (∑ a, ∑ b, if V a b then 0 else
      entry u (seen D a₀) x a T (box j (bob D) j.column b)) ≤ ((L:ℝ)*δ)^2 := by
  have f (a b : I) : (if V a b then 0 else
      entry u (seen D a₀) x a T (box j (bob D) j.column b)) ≤
      if sign a 1 = !sign b 1 then (128000*δ)^2 else 0 := by
    cases h : V a b
    · rw [if_pos (z a b h)]
      exact Tack.cell D (coarse ready) x e a b (z _ _ h)
    · exact ite_nonneg (sq_nonneg _) le_rfl
  refine (sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ => f a b).trans ?_
  have p := D.nonneg
  have y : (363000:ℝ) ≤ L := by exact_mod_cast ready.2.2.2.2.2
  have count : ∀ a : I, (univ.filter (fun b : I => sign a 1 = !sign b 1)).card = 2 := by decide
  simp only [← sum_filter,sum_const,count,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right y p) 2,sq_nonneg δ]

#print axioms signal_loss
end
end MIPStar.Connes.Phase3Wing.Knoll.Rook
