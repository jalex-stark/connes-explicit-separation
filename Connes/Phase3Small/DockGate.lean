import Connes.Phase3Small.DockCheck

namespace MIPStar.Connes.Phase3Small.Dock
open Square Matrix Weft
open Win (sign)
open Tide (slim slim_proj part_sign)
open Harbor (Rates alice bob matchCost hitCost)
open Mux (Meter)
noncomputable section
variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
   {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
   {T : Rect d k} {δ : ℝ} (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem agree (x : Fin l) (y : Fin m) (i j : J) (n : ℕ)
    (q : Agree (w:=w) τ r s u c x y i j n) (b : Bool) :
    Square.Close ((n:ℝ)*δ)
      ((slim (alice D x) i).P b*T) (T*(slim (bob D (Fin.castAdd t y)) j).P b) := by
  have p := Harbor.same D _ _ _ _ q.1
  have h : (matchCost (w:=w) τ r (s.p.x x) (s.p.y (Fin.castAdd t y)):ℝ) ≤ 10*n := by
    exact_mod_cast q.2
  have pos := D.nonneg
  rw [slim_proj,slim_proj]
  cases b
  · rw [Phase3Weft.complement,Phase3Weft.complement,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.mul_one]
    rw [Square.Close,sub_sub_sub_cancel_left]
    exact p.symm.mono (by linarith only [mul_le_mul_of_nonneg_right h pos])
  · exact p.mono (by linarith only [mul_le_mul_of_nonneg_right h pos])

theorem gate (x : Fin l) (y : Fin m) (p : Bool) (n : ℕ)
    (e : Gate (w:=w) τ r s u c x y p n) :
    let Y := bob D (Fin.castAdd t y)
    let P := alice D x
    Square.Close ((n:ℝ)*δ) (part P 0 true*(part P 1 true*(T*part Y 0 p)))
      (part P 1 true*(T*(part Y 0 p*part Y 1 true))) := by
  dsimp only
  have h := D.nonneg
  let a := hitCost (w:=w) τ r (s.p.x x) (s.p.y (Fin.castAdd t y))
  have k : (283:ℝ)*a ≤ 2000*n := by exact_mod_cast e.2.2
  rw [← Matrix.mul_assoc T,← Matrix.mul_assoc (part _ 1 true) (T*_)]
  rw [← slim_proj (alice D x) 0,← slim_proj (bob D _) 1]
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
#print axioms agree
end
end MIPStar.Connes.Phase3Small.Dock
