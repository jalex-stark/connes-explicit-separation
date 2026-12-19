import Connes.Phase3Wing.KnollRound

/-! Charge the coverage of the two masks just once. The difference of
the two conditional operators is contractive by reflection. -/
namespace MIPStar.Connes.Phase3Wing.Knoll
open Square Matrix AltPort Weft Phase3Small
open Mux (Meter)
open Dock (shift comm_bound)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c δ : ℝ}
    {S : M d} {B C E F : M k}
    (p q : Meter Bool d) (u : Meter Bool k)

theorem contraction (s : IsStarProjection S) (Y : Rect d k) :
    size (p.P true*(q.P true*Y)-S*(p.P true*Y)) ≤ size Y := by
  let X := p.P true*(q.P true*Y)-S*(p.P true*Y)
  let A := Clip.reflect s
  let C := Clip.reflect (q.proj true)
  have h : X + X = A.val*(p.P true*Y)-p.P true*(C.val*Y) := by
    simp only [X,A,C,Clip.reflect,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
      Matrix.mul_add,Matrix.add_mul]
    abel
  have i := Weft.restrict_factor (le_refl (size Y)) (p.proj true)
  have j : size (C.val*Y) ≤ size Y := by
    rw [size,rectHSNorm_unitary_mul]
  have l : size (A.val*(p.P true*Y)) ≤ size Y := by
    rw [size,rectHSNorm_unitary_mul]; exact i
  have z := (size_sub_le _ _).trans (add_le_add l (Weft.restrict_factor j (p.proj true)))
  rw [← h,Clip.twice] at z
  change size X ≤ _
  linarith only [z]

set_option maxHeartbeats 600000 in
theorem weak (hs : IsStarProjection S)
    (m : Square.Close a (T*B+T*C) T)
    (v : Square.Close b (q.P true*(T*B)) (T*E))
    (w : Square.Close c (q.P true*(T*C)) (T*F))
    {l r : ℝ}
    (f : Square.Close l (S*(p.P true*(T*B))) (p.P true*(T*E)))
    (g : Square.Close r (S*(p.P true*(T*C))) (p.P true*(T*F))) :
    Square.Close (a+(b+c)+(l+r)) (p.P true*(q.P true*T)) (S*(p.P true*T)) := by
  let X := p.P true*(q.P true*(T*B+T*C))-S*(p.P true*(T*B+T*C))
  have z : size X ≤ b+c+(l+r) := by
    have y := (v.add w).lproj (p.proj true)
    simp only [Matrix.mul_add] at y
    unfold X
    simp only [Matrix.mul_add]
    exact y.trans (f.add g).symm
  have h := (contraction p q hs (T-(T*B+T*C))).trans m.symm
  have t : Square.Close a (p.P true*(q.P true*T)-S*(p.P true*T)) X := by
    rw [Square.Close,show p.P true*(q.P true*T)-S*(p.P true*T)-X =
      p.P true*(q.P true*(T-(T*B+T*C)))-S*(p.P true*(T-(T*B+T*C))) by
        simp only [X,Matrix.mul_sub]; abel]
    exact h
  exact t.bound.trans (by linarith only [z])

set_option maxHeartbeats 1800000 in
theorem price (hs : IsStarProjection S) (e : IsStarProjection E) (h : IsStarProjection F)
    (_hp : 0 ≤ δ)
    (s : Square.Close (19000*δ) (p.P true*T) (T*u.P true))
    (m : Square.Close (15000*δ) (T*B+T*C) T)
    (v : Square.Close (28800*δ) (q.P true*(T*B)) (T*E))
    (w : Square.Close (39500*δ) (q.P true*(T*C)) (T*F))
    (f : Square.Close (24000*δ) (S*(p.P true*(T*B))) (p.P true*(T*E)))
    (g : Square.Close (29000*δ) (S*(p.P true*(T*C))) (p.P true*(T*F))) :
    size (q.P true*p.P true*T-p.P true*q.P true*T)^2 ≤ (301000*δ)^2 := by
  have z := weak p q hs m v w f g
  rw [← Matrix.mul_assoc] at v w
  have t := Phase3Gap.Fork.combined (q.proj true) e h m v w
  apply (comm_bound p q hs (shift p u s) t z).trans
  linarith only [sq_nonneg δ]

#print axioms price
end
end MIPStar.Connes.Phase3Wing.Knoll
