import Deprecated.Connes.Phase3Small.TackCostBase
import Deprecated.Connes.Phase3Small.TackCheck

/-! Declarations formerly in `Connes.Phase3Small.TackCost` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Tack
open Square Matrix AltPort Finset Weft Phase3Weft
open Win (sign)
open Harbor (Rates alice bob)
open Fern (Seed)
open Dock (Aim seen)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {a₀ : Aim l m t} {j : Job l m t} {Z : Fin t → Seed m t} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
    (ready : Ready (w:=w) τ r s u c a₀ j Z L)
set_option maxHeartbeats 1800000

include ready

theorem signal_loss (x : Fin l ⊕ Fin t) (e : Exception j x) (V : I → I → Bool)
    (z : ∀ a b, V a b = false → sign a 1 = !sign b 1) :
    (∑ a, ∑ b, if V a b then 0 else
      entry u (seen D a₀) x a T (box j (bob D) j.column b)) ≤ ((L:ℝ)*δ)^2 := by
  have f (a b : I) : (if V a b then 0 else
      entry u (seen D a₀) x a T (box j (bob D) j.column b)) ≤ (128000*δ)^2 := by
    cases h : V a b
    · exact cell D ready x e a b (z _ _ h)
    · exact sq_nonneg _
  refine (sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ => f a b).trans ?_
  have p := D.nonneg
  have y : (580000:ℝ) ≤ L := by exact_mod_cast ready.2.2.2.2.2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right y p) 2,sq_nonneg δ]

end
end MIPStar.Connes.Phase3Small.Tack
