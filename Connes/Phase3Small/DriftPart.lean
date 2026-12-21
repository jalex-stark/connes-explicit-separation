import Connes.Phase3Small.DriftCuts

/-! Both orders of a moved row, with right answers grouped by
the rejected sign. The commutator budget is paid once per row. -/
namespace MIPStar.Connes.Phase3Small.Drift
open Square Matrix Finset Weft AltPort Phase3Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Coast.Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Tide.Ready (w:=w) r s u c)
    (valid : u.Valid c)

def mask (V : I → I → Bool) (i : J) (p : Bool) := ban V (fun a => sign a i) p

theorem mask_true (V : I → I → Bool) (i : J) {a b : I} (e : V a b = false) :
    mask V i (sign a i) b = true := decide_eq_true ⟨a,rfl,e⟩

theorem same {x : Fin n} {y : Fin m} (o : c.row x = none)
    {a b z : I} (e : c.check x y z b = false) (v : sign a (c.color y) = sign z (c.color y)) :
    c.check x y a b = false := by
  simp only [Board.check,o,v] at e ⊢
  exact e

end
end MIPStar.Connes.Phase3Small.Drift
