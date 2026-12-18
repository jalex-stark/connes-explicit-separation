module

public import Connes.BlockWing.Slot

@[expose] public section
/-! A sign reversing the slot label has small diagonal compression.
The mirror of the label is only used at the initial state. -/
namespace MIPStar.Connes.BlockWing

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross Prism
noncomputable section
variable {d k : ℕ} {T Y : Rect d k} {δ a : ℝ}
  {P F G : M d} {B S : U d} {V : U k}

theorem right_slot (h : Slot T F δ) (m : Step (80*δ) T T S V)
    (p : IsStarProjection G) (e : Square.Close a (G*L B T) (G*T)) :
    Square.Close (224*δ+a) (G*L B (L S (F*T))) (G*L S (F*T)) := by
  obtain ⟨R,r,u⟩ := h.mirror
  have x := u.L S
  rw [inner_mat] at x
  have y := x.trans (Square.Close.rproj m r)
  have t := (e.R V).rproj r
  have f := (y.L B).lproj p
  have z := y.lproj p
  simp only [L,Square.R,Matrix.mul_assoc] at f t z
  exact ((f.trans t).trans z.symm).mono (by linarith)

theorem anti_slot (h : Slot T F δ) (e : Slide T a B S true) :
    Square.Close (a+64*δ) (L B (L S (F*T))) (-(L S (L B (F*T)))) := by
  obtain ⟨R,r,u⟩ := h.mirror
  have t : Square.Close a (L B (L S T)) (-(L S (L B T))) := by
    rw [← L_mul,← L_mul,← L_neg]
    exact e
  have x := u.L (B*S)
  have y := u.L (S*B)
  rw [L_mul,L_mul,inner_mat,inner_mat] at x y
  have q := t.rproj r
  rw [Matrix.neg_mul] at q
  exact ((x.trans q).trans y.neg.symm).mono (by linarith)

theorem half (e : Square.Close a Y (-Y)) : size Y ≤ a/2 := by
  rw [Square.Close,sub_neg_eq_add,Clip.twice] at e
  linarith

theorem diagonal (h : Aligned T F B δ) (e : Slide T a B S true)
    (m : Step (80*δ) T T S V) :
    Square.Close (a+2048*δ) (F*L S (F*T)) 0 := by
  have t := right_slot h.toSlot m h.proj h.back
  have x := (anti_slot h.toSlot e).lproj h.proj
  have z := ((h.front.L S).lproj h.proj).neg
  rw [Matrix.mul_neg] at x
  have r := half ((t.symm.trans x).trans z)
  have i := (rectHSNorm_nonneg _ _).trans e
  have j := (rectHSNorm_nonneg _ _).trans h.front
  exact Wire.at_zero (r.trans (by linarith only [i,j]))

#print axioms diagonal
end
end MIPStar.Connes.BlockWing
