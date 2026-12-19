import Connes.Phase3Wing.NacreExchange

/-! The two direction estimates commute the sign past the product
selector. Transfer this commutator to the original right projections. -/
namespace MIPStar.Connes.Phase3Wing.Nacre
open Matrix AltPort Square Trit Clip Cross
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
variable {d k w : ℕ} {δ : ℝ} {T : Rect d k} {a p b s : U d} {u v : U k}
  {i j : Pin w}

theorem bridge (m : Step (80*δ) T T s u) (t : Step (80*δ) T T p v)
    (h : AtVec T (8192*δ) (a*s) b)
    (x : Slide T (1250000*δ) a p true) (y : Slide T (25200000*δ) s p true) (n : 0 ≤ δ) :
    AtVec T (26500000*δ) (b*p) (p*b) := by
  have w := x.prepend y m
  have f := (h.symm.right t).trans w
  have q := (show AtVec T _ (b*p) (p*(a*s)) from f).trans (h.left p)
  exact q.mono (by linarith only [n])

theorem mirror_pair {Q : Clip.Bits w k} {g : Registers T Q δ}
    (h : AtVec T (26500000*δ) (g.u i * g.u j) (g.u j * g.u i)) :
    Near T (Clip.read Q i) (Clip.read Q j) (30000*(12/5*δ)) := by
  have a := (g.mirrored i).comp (g.mirrored j)
  have b := (g.mirrored j).comp (g.mirrored i)
  have t := ((Square.Close.symm a).trans h).trans b
  rw [R_mul,R_mul,Registers.v,Registers.v,sign_R,sign_R,sign_R,sign_R] at t
  let X := T*Clip.read Q i*Clip.read Q j
  let Y := T*Clip.read Q j*Clip.read Q i
  have z : Square.Close (26501000*δ) ((X+X)+(X+X)) ((Y+Y)+(Y+Y)) := by
    have u : Square.Close (26501000*δ) _ _ := t.mono (by linarith only [g.nonneg])
    rw [Square.Close] at u ⊢
    unfold X Y
    convert u using 2
    simp only [Matrix.sub_mul,Matrix.add_mul]
    abel
  exact doubled (doubled (b:=13250500*δ) z (by linarith)) (by linarith only [g.nonneg])

#print axioms bridge
#print axioms mirror_pair
end
end MIPStar.Connes.Phase3Wing.Nacre
