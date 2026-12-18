module

public import Connes.BlockWing.Diagonal
public import Connes.BlockWing.Clash

@[expose] public section
/-! Mixed terms in a compression are small because opposite signs
come from disjoint slots. -/
namespace MIPStar.Connes.BlockWing

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross Prism
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ a : ℝ} {P H F G J : M d}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {q : Pin w}
  {X : Obs d} {S B : U d} {V : U k}

theorem suffix (b : Slot T G δ) (f : IsStarProjection F) (j : IsStarProjection J)
    (u : size (F*(J*T)) ≤ 512*δ) : Square.Close (544*δ) (F*(J*(G*T))) 0 := by
  obtain ⟨R,r,h⟩ := b.mirror
  have t := ((h.lproj j).lproj f)
  rw [← Matrix.mul_assoc J T,← Matrix.mul_assoc F (J*T) R] at t
  have z := (Wire.at_zero u).rproj r
  rw [Matrix.zero_mul] at z
  exact (t.trans z).mono (by linarith)

theorem middle (b : Slot T G δ) (f : IsStarProjection F) (j : IsStarProjection J)
    (u : size (F*(J*T)) ≤ 512*δ) (v : size (H*(G*T)) ≤ 512*δ) :
    Square.Close (1056*δ) (F*((H+J)*(G*T))) 0 := by
  have t := (Wire.at_zero v).lproj f
  have x := t.add (suffix b f j u)
  rw [Matrix.mul_zero,zero_add,← Matrix.mul_add,← Matrix.add_mul] at x
  exact x.mono (by linarith)

theorem slot_act (b : Slot T G δ) (e : AtVec T (86*δ) S B) :
    Square.Close (150*δ) (L S (G*T)) (L B (G*T)) := by
  obtain ⟨R,r,h⟩ := b.mirror
  have x := h.L S
  have y := h.L B
  rw [inner_mat] at x y
  exact ((x.trans (Square.Close.rproj e r)).trans y.symm).mono (by linarith)

theorem key_act (g : Registers T Q δ) (q : Pin w)
    (e : Square.Close (3*δ) (active X*T) (T*Clip.read Q q)) :
    AtVec T (86*δ) (g.u q) (sign (active_proj X)) := by
  have t := factor ((g.agree q).trans e.symm)
  have z := Cross.reverse t (Square.Close.refl T)
  rw [AtVec,Registers.u,sign_L,sign_L]
  exact z.mono (by linarith)

theorem mixed (b : Slot T G δ) (f : IsStarProjection F) (r : F*G = 0)
    (a : P = active X) (e : AtVec T (86*δ) S (sign (active_proj X)))
    (u : Square.Close (1056*δ) (F*(P*(G*T))) 0) :
    Square.Close (2262*δ) (F*L S (G*T)) 0 := by
  subst P
  have z := factor u
  rw [zero_add] at z
  have t := (slot_act b e).lproj f
  rw [sign_L,Matrix.mul_sub,Matrix.mul_add,
    ← Matrix.mul_assoc F G,r,Matrix.zero_mul,sub_zero] at t
  exact (t.trans z).mono (by linarith)

#print axioms mixed
end
end MIPStar.Connes.BlockWing
