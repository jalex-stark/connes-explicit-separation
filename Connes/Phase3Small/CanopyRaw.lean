import Connes.Phase3Small.CanopyGame

namespace MIPStar.Connes.Phase3Small.Canopy
open Square Matrix Finset Weft Phase3Weft
open Harbor (Rates alice bob)
open Loft (face_axis)
open Fern (Seed)
noncomputable section
variable {n m l t h k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
  {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
  {T : Rect h k} {δ : ℝ} {d : Design l m t} {Z : Fin t → Seed m t} {L : ℕ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
  (drives : Drives D L) (ready : Ready (w:=w) τ r s u c d Z L)
  (valid : u.Valid c)

include drives ready valid
theorem moved (i : Fin t) (y : Fin m) (hy : y ∈ c.choices (u.moved i).old)
    (bound : Plain (w:=w) τ r s u c d Z L (.inr i) y) :
    let z := u.moved i
    loss (seen D d) z.first z.last T (bob D (Fin.castAdd t y)) (c.check z.old y) ≤ ((L:ℝ)*δ)^2 := by
  dsimp only
  have row := ready.2.2.1 i
  cases h : d.repair i with
  | some j =>
    simp only [Row,h] at row
    obtain ⟨e,v,w,z,f⟩ := row
    rw [e] at hy ⊢
    exact drives (d.mast j) z f _ (by simp only [seen,v]) (by simp only [seen,w]) y hy
  | none =>
    simp only [Row,h] at row
    have t₂ := cheap D i row
    obtain ⟨f',g',_⟩ := row
    rcases bound with bad|⟨site,k,l'⟩
    · exact False.elim (bad h)
    have eq : loss (seen D d) (u.moved i).first (u.moved i).last T
        (bob D (Fin.castAdd t y)) (c.check (u.moved i).old y) =
        loss (alice D) (u.moved i).first (u.moved i).last T
        (bob D (Fin.castAdd t y)) (c.check (u.moved i).old y) := by
      simp only [loss,readBit,seen,f',g']
    rw [eq]
    have hY : bob D (Fin.castAdd t y) = bob (s:=via s d i) D (Fin.castAdd t y) := by
      unfold bob
      rw [site]
    rw [hY]
    obtain ⟨o,e,p,z,touched⟩ := valid.rows i
    by_cases bad : ∃ a b, c.check (u.moved i).old y a b = false
    · obtain ⟨a,b,w⟩ := bad
      rcases touched _ _ (active o w) with q|q
      · exact face_axis (s:=via s d i) D y o p q (k q) w e t₂
      · rw [loss_comm]
        apply face_axis (s:=via s d i) D y o z q (l' q) w e.symm
        rw [← size_neg]
        simpa only [Phase3Weft.comm,delta,neg_sub,size] using t₂
    · have yes (a b : I) : c.check (u.moved i).old y a b = true :=
        by cases e' : c.check (u.moved i).old y a b with
           | true => rfl
           | false => exact False.elim (bad ⟨a,b,e'⟩)
      simp only [loss,yes,if_true,sum_const_zero]
      exact sq_nonneg _


theorem raw (x : Fin l ⊕ Fin t) (witness : u.restore (u.source x) = x) (y : Fin m) (v : y ∈ c.choices (u.source x))
    (bound : Plain (w:=w) τ r s u c d Z L x y) :
    (∑ a, ∑ b, if c.check (u.source x) y a b then 0 else
      entry u (seen D d) x a T (((bob D) (Fin.castAdd t y)).P b))
        ≤ ((L:ℝ)*δ)^2 := by
  cases x with
  | inr i => exact moved D drives ready valid i y v bound
  | inl x =>
    change Tack.Existing (w:=w) τ r s u c L x y at bound
    refine le_trans ?_ (Harbor.unchanged D x _ bound.1 bound.2)
    refine le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
    rw [u.compare c _ _ v]
    simp only [Layout.source, Sum.elim_inl]
    split
    · rfl
    · simp only [entry,operator,flipped,Sum.elim_inl,seen,ready.2.1 x witness]
      let Z := size ((D.a (s.p.x x)).P a*T*(D.b (s.p.y (Fin.castAdd t y))).P b)
      change (Z^2+Z^2)/2 = Z^2
      ring

#print axioms raw
end
end MIPStar.Connes.Phase3Small.Canopy
