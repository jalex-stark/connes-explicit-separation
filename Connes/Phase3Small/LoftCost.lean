import Connes.Phase3Small.LoftCheck

namespace MIPStar.Connes.Phase3Small.Loft
open Square Matrix Finset Weft AltPort
open Tide (slim slim_proj)
open Harbor (Rates hit cost matchCost hitCost alice bob)
open Phase3Weft (comm)
noncomputable section
variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers} {s : Relay l (m+t)}
   {u : Layout n l t} {c : Board n m}
   {T : Rect d k} {δ : ℝ}
   (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem comm_price (i : Fin t) (row : Seed m t) (e : Valid (w:=w) τ r s u c i row) :
    let f := (u.moved i).first
    let g := (u.moved i).last
    size (comm (alice D f.index) (alice D g.index) f.axis g.axis T)^2 ≤
      (charge (w:=w) τ r s u i row : ℝ)/2000^2*δ^2 := by
  cases row with
  | inl j => exact Harbor.comm_price (z:=fun _ => j) D i e
  | inr z =>
    change Proven (w:=w) τ r s u c i z at e
    have a := first D _ _ _ _ _ e.1
    have b := Harbor.same D _ _ _ _ e.2.1
    have h := second D _ _ _ _ _ e.2.2.1
    rw [← slim_proj,← slim_proj] at b
    have dpos := D.nonneg
    have k : (200*(rawA (w:=w) τ r s u i z : ℝ)+283*(rawH (w:=w) τ r s u i z : ℝ))^2+
        (200*(rawA (w:=w) τ r s u i z : ℝ)+283*(rawH (w:=w) τ r s u i z : ℝ)+
        200*(rawA (w:=w) τ r s u i z : ℝ)+200*(rawB (w:=w) τ r s u i z : ℝ))^2 ≤
          (z.price : ℝ)^2 := by exact_mod_cast e.2.2.2
    unfold rawA rawB rawH at k
    have l := turn _ _ _ _ _ (c:=(z.price:ℝ)/2000*δ) a b h
      (by linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg δ)]) (by positivity)
    simp only [slim_proj] at l
    apply (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) l 2).trans
    unfold charge
    dsimp only
    unfold rawA rawB
    push_cast
    exact le_of_eq (by ring)

#print axioms comm_price
end
end MIPStar.Connes.Phase3Small.Loft
