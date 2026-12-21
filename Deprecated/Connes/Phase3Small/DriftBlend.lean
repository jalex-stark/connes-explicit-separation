import Deprecated.Connes.Phase3Small.DriftOuter
import Deprecated.Connes.Phase3Small.DriftPart

namespace MIPStar.Connes.Phase3Small.Drift
open Square Matrix Finset Weft AltPort Phase3Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Coast.Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Tide.Ready (w:=w) r s u c)
    (valid : u.Valid c) (paid : Coast.Paid (w:=w) r s (u.board c) 600000)
    (chk : Checked (w:=w) r s (u.board c))
include h
theorem face {x : Fin n} (y : Fin m) (o : c.row x = none) {f z : Face l}
    (p : f.Match c x (u.origin f.index)) (q : c.color y = f.axis)
    (v : Tide.reliable (w:=w) r s u c f.index = true) (e : f.axis ≠ z.axis)
    (w' : size (comm (Tide.left D f.index) (Tide.left D z.index) f.axis z.axis T)^2 ≤ (55000*δ)^2) :
    loss (Tide.left D) f z T (Tide.right D (Fin.castAdd t y)) (c.check x y) ≤ (87000*δ)^2 := by
  refine side _ e ?_ (bundle D h o p q v) w'
  intro b a a' h₁ h₂
  rw [← q]
  exact Phase3Weft.reject_sign o _ _ _ h₁ h₂

include ready valid
theorem moved (i : Fin t) (y : Fin m) :
    let z := u.moved i
    loss (Tide.left D) z.first z.last T (Tide.right D (Fin.castAdd t y)) (c.check z.old y) ≤ (87000*δ)^2 := by
  dsimp only
  obtain ⟨o,e,p,z,touched⟩ := valid.rows i
  by_cases bad : ∃ a b, c.check (u.moved i).old y a b = false
  · obtain ⟨a,b,w⟩ := bad
    have t₁ := Tide.turn D h ready i a
    change size (delta (part _ _ _) (part _ _ _) T) ≤ _ at t₁
    rw [same_left,same_right] at t₁
    have t₂ := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) t₁ 2
    rcases touched _ _ (active o w) with q|q
    · exact face D h y o p q (ready i).1 e t₂
    · rw [loss_comm]
      apply face D h y o z q (ready i).2.1 e.symm
      rw [← size_neg]
      simpa only [Phase3Weft.comm,delta,neg_sub,size] using t₂
  · have yes (a b : I) : c.check (u.moved i).old y a b = true :=
      by cases e' : c.check (u.moved i).old y a b with
         | true => rfl
         | false => exact False.elim (bad ⟨a,b,e'⟩)
    simp only [loss,yes,if_true,sum_const_zero]
    exact sq_nonneg _

include paid chk
theorem price (x : Fin l ⊕ Fin t) (y : Fin m) (v : y ∈ c.choices (u.source x)) :
    (∑ a, ∑ b, if c.check (u.source x) y a b then 0 else
      entry u (Coast.trial D h paid).P x a T (((Coast.trial D h paid).Q (Fin.castAdd t y)).P b))
        ≤ (87000*δ)^2 := by
  change (∑ a, ∑ b, if c.check (u.source x) y a b then 0 else
    entry u (Tide.left D) x a T (((D.b (s.p.y (Fin.castAdd t y))).obs id).P b)) ≤ _
  rw [Tide.whole]
  cases x with
  | inr i => exact moved D h ready valid i y
  | inl x =>
    refine le_trans ?_ (unchanged D h paid chk x _ (u.known c _ y v))
    refine le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
    rw [u.compare c _ _ v]
    simp only [Layout.source, Sum.elim_inl]
    split
    · rfl
    · let Z := size ((D.a (s.p.x x)).P a*T*(D.b (s.p.y (Fin.castAdd t y))).P b)
      change (Z^2+Z^2)/2 = Z^2
      ring

#print axioms moved
#print axioms price
end
end MIPStar.Connes.Phase3Small.Drift
