module

public import Connes.BlockWing.Patch

@[expose] public section
/-! Two ways to deduce anticommutation from a vanishing compression.
Use either complementary activations or a reflection exchanging them. -/
namespace MIPStar.Connes.BlockWing

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross Prism
noncomputable section
variable {d k w n t : ℕ} {T : Rect d k} {δ a : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {p s b : Pin w}
  {P S : U d}

theorem pair (u : Vanishes T a P S) (v : Vanishes T a (-P) S) :
    Slide T (a/2) S P true := by
  let Z := L S (L P T) + L P (L S T)
  have h := Cross.reverse u v
  have c : Square.Close (a+a) (Z+Z) (-(Z+Z)) := by
    simp only [patch,L_neg,add_L,inner_neg] at h
    unfold Z
    convert h using 1 <;> abel
  have y := Twine.eq_opp c
  rw [show (a+a)/2 = a by ring] at y
  change Square.Close _ (L (S*P) T) (L (-(P*S)) T)
  rw [L_neg,L_mul,L_mul]
  exact Twine.eq_opp y

theorem price_mul {m : ℕ} (u : 0 ≤ δ) (h : m*(n+1) ≤ t+1) :
    (m:ℝ)*price δ n ≤ price δ t := by
  rw [price,price,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast h

theorem both (u : Vanishes T (129*price δ n) P S)
    (v : Vanishes T (129*price δ n) (-P) S) (d : 0 ≤ δ) (e : 9*(n+1) ≤ t+1) :
    Slide T (8*price δ t) S P true := by
  have r := price_mul d e
  norm_num at r
  exact (pair u v).mono (by linarith only [d,price_base d n,r])

theorem goal (u : Vanishes T (129*price δ n) (g.u p) (g.u s))
    (v : Slide T (8*price δ n) (g.u b) (g.u p) true)
    (h : AtVec T (2048*δ) (g.u b * g.u s) (g.u s * g.u b))
    (e : 21*(n+1) ≤ t+1) :
    Slide T (8*price δ t) (g.u p) (g.u s) true := by
  have r := price_mul g.nonneg e
  norm_num at r
  have c := Twine.anti v h (g.mirrored b) (g.mirrored p) (g.mirrored s) u
  exact (Twine.switch c).mono (by linarith only [g.nonneg,price_base g.nonneg n,r])

#print axioms both
#print axioms goal
end
end MIPStar.Connes.BlockWing
