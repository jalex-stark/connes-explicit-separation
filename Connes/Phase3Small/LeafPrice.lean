import Connes.Phase3Small.Leaf

namespace MIPStar.Connes.Phase3Small.Leaf
open Square Matrix Weft AltPort
open Tide (slim slim_proj)
open Harbor (Rates hitCost matchCost alice bob)
open Fern (Seed)
variable {d k n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers)
   (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)

def Valid (i : Fin t) (p : Fern.Path m) (z : Seed m t) : Prop :=
  let f := (u.moved i).first
  let g := (u.moved i).last
  let y := Fin.natAdd m i
  Feather.Same (w:=w) s u c f.index y f.axis f.axis ∧
  Fern.Cross (w:=w) s u c g.index g.axis p ∧
  Feather.Branch (w:=w) s u c g.index y f.axis g.axis ∧
  matchCost (w:=w) τ r (s.p.x f.index) (s.p.y y) ≤ 120000 ∧
  Fern.bill (w:=w) τ r s g.index p ≤ 62000*2000 ∧
  283*hitCost (w:=w) τ r (s.p.x g.index) (s.p.y y) ≤ 28000*2000 ∧
  (122000*2000)^2 ≤ Loft.charge (w:=w) τ r s u i (Fern.credit i z)

instance (i : Fin t) (p : Fern.Path m) (z : Seed m t) :
    Decidable (Valid (w:=w) τ r s u c i p z) := by unfold Valid; dsimp only; infer_instance

noncomputable section
variable {τ r s u c} {T : Rect d k} {δ : ℝ}
   (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
set_option maxHeartbeats 1700000

theorem comm_price (i : Fin t) (p : Fern.Path m) (z : Seed m t)
    (e : Valid (w:=w) τ r s u c i p z) :
    let f := (u.moved i).first
    let g := (u.moved i).last
    size (Phase3Weft.comm (alice D f.index) (alice D g.index) f.axis g.axis T)^2 ≤
      (Loft.charge (w:=w) τ r s u i (Fern.credit i z) : ℝ)/2000^2*δ^2 := by
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇⟩ := e
  let f := (u.moved i).first
  let g := (u.moved i).last
  let y := Fin.natAdd m i
  have A : (matchCost (w:=w) τ r (s.p.x f.index) (s.p.y y) : ℝ) ≤ 120000 := by exact_mod_cast s₄
  have B : (Fern.bill (w:=w) τ r s g.index p : ℝ) ≤ 62000*2000 := by exact_mod_cast s₅
  have C : 283*(hitCost (w:=w) τ r (s.p.x g.index) (s.p.y y) : ℝ) ≤ 28000*2000 :=
    by exact_mod_cast s₆
  have H : (122000*2000:ℝ)^2 ≤ Loft.charge (w:=w) τ r s u i (Fern.credit i z) := by exact_mod_cast s₇
  have h := D.nonneg
  obtain ⟨_,v⟩ := Fern.run D _ _ _ s₂
  apply (turn _ _ _ _ _ (a:=12000*δ) (b:=62000*δ) (c₀:=28000*δ)
    ((Harbor.same D _ _ _ _ s₁).mono (by linarith only [mul_le_mul_of_nonneg_right A h]))
    (v.mono (by linarith only [mul_le_mul_of_nonneg_right B h]))
    ((Harbor.branch D _ _ _ _ s₃).mono (by linarith only [mul_le_mul_of_nonneg_right C h]))).trans
  linarith only [mul_le_mul_of_nonneg_right H (sq_nonneg δ),sq_nonneg δ]

#print axioms comm_price
end
end MIPStar.Connes.Phase3Small.Leaf
