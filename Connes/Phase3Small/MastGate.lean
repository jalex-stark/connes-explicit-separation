import Connes.Phase3Small.MastCheck

namespace MIPStar.Connes.Phase3Small.Mast
open Square Matrix Weft
open Win (sign)
open Tide (slim slim_proj part_sign)
open Harbor (Rates alice bob matchCost hitCost)
open Mux (Meter)
noncomputable section
variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
   {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
   {T : Rect d k} {δ : ℝ} (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem cross (x : Double.Slot) (y : Fin m) (i : J) (b p : Bool) (n : ℕ)
    (e : Link (w:=w) τ r s u c x y i b p n) :
    Square.Close ((n:ℝ)*δ) ((slim (Tide.plain (D.a x)) i).P b*T)
      (T*part (bob D (Fin.castAdd t y)) 0 p) := by
  have h : (matchCost (w:=w) τ r x (s.p.y (Fin.castAdd t y)):ℝ) ≤ 10*n := by
    exact_mod_cast e.2
  have pos := D.nonneg
  rw [slim_proj]
  exact (Fern.link D _ _ _ _ _ e.1).mono (by linarith only [mul_le_mul_of_nonneg_right h pos])

theorem slice (x : Fin l) (y : Fin m) (j : J) (p : Bool) (n : ℕ)
    (e : Cut (w:=w) τ r s u c x y j p n) :
    let Y := bob D (Fin.castAdd t y)
    Square.Close ((n:ℝ)*δ)
      ((slim (alice D x) j).P true*(T*part Y 0 p)) (T*part Y 0 p*part Y 1 true) := by
  have h : 283*(Ivy.branch (w:=w) τ r s x y : ℝ) ≤ 2000*n := by exact_mod_cast e.2
  exact (Ivy.cut D _ _ _ _ e.1).mono (by linarith only [mul_le_mul_of_nonneg_right h D.nonneg])

theorem gate (x : Fin l) (y : Fin m) (i j : J) (p : Bool) (n : ℕ)
    (e : Gate (w:=w) τ r s u c x y i j p n) :
    let Y := bob D (Fin.castAdd t y)
    let P := alice D x
    Square.Close ((n:ℝ)*δ) (part P j true*(part P i true*(T*part Y 0 p)))
      (part P i true*(T*(part Y 0 p*part Y 1 true))) := by
  dsimp only
  have h := D.nonneg
  let a := hitCost (w:=w) τ r (s.p.x x) (s.p.y (Fin.castAdd t y))
  have k : (283:ℝ)*a ≤ 2000*n := by exact_mod_cast e.2.2
  rw [← Matrix.mul_assoc T,← Matrix.mul_assoc (part _ i true) (T*_)]
  rw [← slim_proj (alice D x) j,← slim_proj (bob D _) 1]
  refine (Phase3Gap.paired _ _ _ _ (show 0 ≤ (a:ℝ)/10*δ by positivity) ?_ ?_).mono
    (by linarith only [mul_le_mul_of_nonneg_right k h])
  all_goals
    simp only [slim_proj,Bool.not_true]
    unfold alice bob
    rw [part_sign,part_sign,part_sign,part_sign,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Nine.both, Matrix.mul_assoc _ _ ((Meter.post _ _).P _),Nine.both]
    apply D.hit _ _ e.1
    intro i j hi hj
    rw [Prod.mk.injEq] at hi hj
    apply Bool.eq_false_iff.mpr
    intro z
    have t := e.2.1 i j z hi.2 hj.1
    simp [hi.1,hj.2] at t

#print axioms gate
#print axioms cross
#print axioms slice
end
end MIPStar.Connes.Phase3Small.Mast
