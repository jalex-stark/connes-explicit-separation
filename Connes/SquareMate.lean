module

public import Connes.SquareRect

@[expose] public section
/-! SQUARES `3.1 and 3.4. Right factors are passed to the opposite side
only with a proved mirror estimate. Endpoints of a step may differ. -/
namespace MIPStar.Connes.Square

open ThomGame.Analysis Matrix
noncomputable section
variable {d k : ℕ} {a b : ℝ} {X Y Z : Rect d k} {u v w : U d} {s t : U k}

theorem Close.L (h : Close a X Y) (u : U d) : Close a (L u X) (L u Y) := h.left u
theorem Close.R (h : Close a X Y) (v : U k) : Close a (R v X) (R v Y) := h.right v

/-- A unitary transport from X to Y with a right unitary correction. -/
def Step (a : ℝ) (X Y : Rect d k) (u : U d) (s : U k) :=
  Close a (L u X) (R s Y)

/-- Compare two Alice words on a specific vector. -/
def AtVec (X : Rect d k) (a : ℝ) (u v : U d) := Close a (L u X) (L v X)

namespace Step

theorem one (X : Rect d k) : Step 0 X X 1 1 := by
  rw [Step,L_one,R_one]
  exact .refl X

theorem mono (h : Step a X Y u s) (p : a ≤ b) : Step b X Y u s := le_trans h p

theorem comp (h : Step a Y Z u s) (g : Step b X Y v t) : Step (a+b) X Z (u*v) (s*t) := by
  rw [Step,L_mul,R_mul, add_comm]
  have m := Close.L g u
  rw [LR] at m
  exact m.trans (Close.R h t)

theorem inv (h : Step a X Y u s) : Step a Y X u⁻¹ s⁻¹ := by
  have l := Close.L h u⁻¹
  rw [← L_mul, inv_mul_cancel, L_one, LR] at l
  have r := l.symm.R s⁻¹
  rw [← R_mul, mul_inv_cancel,R_one] at r
  exact r

theorem same (h : Step a X Y u s) (g : Step b X Y v s) : AtVec X (a+b) u v :=
  Close.trans h (Close.symm g)

theorem scale (h : Step a X Y u s) (c : ℂ) : Step (‖c‖*a) (c • X) (c • Y) u s := by
  rw [Step, Close, L, R, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    size, rectHSNorm_smul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

end Step

namespace AtVec

theorem refl (X : Rect d k) (u : U d) : AtVec X 0 u u := Close.refl _
theorem mono (h : AtVec X a u v) (p : a ≤ b) : AtVec X b u v := le_trans h p
theorem symm (h : AtVec X a u v) : AtVec X a v u := Close.symm h
theorem trans (h : AtVec X a u v) (g : AtVec X b v w) : AtVec X (a+b) u w := Close.trans h g

theorem neg (h : AtVec X a u v) : AtVec X a (-u) (-v) := by
  rw [AtVec,L_neg,L_neg]; exact Close.neg h

theorem left (h : AtVec X a u v) (w : U d) : AtVec X a (w*u) (w*v) := by
  rw [AtVec,L_mul,L_mul]
  exact Close.L h w

theorem right (h : AtVec X a u v) (g : Step b X X w s) :
    AtVec X (a+2*b) (u*w) (v*w) := by
  rw [AtVec,L_mul,L_mul]
  have m := Close.L g u
  have n := Close.L g v
  rw [LR] at m n
  exact ((m.trans (Close.R h s)).trans n.symm).mono (by ring_nf; exact le_rfl)

theorem cancel_right (h : AtVec X a (u*w) (v*w)) (g : Step b X X w s) :
    AtVec X (a+2*b) u v := by
  have t := h.right g.inv
  rw [mul_inv_cancel_right,mul_inv_cancel_right] at t
  exact t

theorem to_step (h : AtVec X a u v) (g : Step b X Y v s) : Step (a+b) X Y u s :=
  Close.trans h g

theorem scale (h : AtVec X a u v) (c : ℂ) : AtVec (c • X) (‖c‖*a) u v := by
  rw [AtVec, Close, L, L, Matrix.mul_smul, Matrix.mul_smul, ← smul_sub,
    size, rectHSNorm_smul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

end AtVec

#print axioms Step.comp
#print axioms Step.inv
#print axioms AtVec.right

end
end MIPStar.Connes.Square
