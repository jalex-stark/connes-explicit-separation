import Connes.Phase3Gap.TightTurn
import Connes.SaberSeal
import Connes.Weft.Equal
import Connes.FocusAttempt

/-! Square the commutator estimate before rounding the constants.
For two projections, complementing either bit reverses its sign.
Consequently the same commutator energy works for every rejected bit. -/
namespace MIPStar.Connes.Phase3Weft
open Square Matrix AltPort Finset Weft
open Phase3Gap (split_norm)
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {P R : Obs d} {Q : Obs k} {ε : ℝ}
set_option maxHeartbeats 1100000

theorem triangle (A B : Rect d k) :
    size (A-B)^2 ≤ 2*(size A^2 + size B^2) := by
  have v := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (Square.size_sub_le A B) 2
  linarith only [v,sq_nonneg (size A-size B)]

theorem weighted (A B : Rect d k) :
    3*size A^2 ≤ 12*size B^2 + 4*size (A-B)^2 := by
  have c : Square.Close (size (A-B)) A B := le_rfl
  have v := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) c.bound 2
  linarith only [v,sq_nonneg (3*size B-size (A-B))]

theorem mirror_sq {j : J} (p : Bool)
    (h : ∀ a b, sign a j ≠ sign b j → 32*size (P.P a*T*Q.P b) ≤ ε) :
    size (part P j p*T - T*part Q j p)^2 ≤ 8*(ε/32)^2 := by
  rw [← Phase3Gap.Tight.slim_proj,← Phase3Gap.Tight.slim_proj,split_norm]
  have u := Phase3Gap.Tight.block p (!p) (by cases p <;> decide) h
  have v := Phase3Gap.Tight.block (!p) p (by cases p <;> decide) h
  linarith only [u,v]

def delta (A B : M d) (X : Rect d k) := B*A*X-A*B*X

theorem turn_sq {i j : J}
    (u : ∀ a b, sign a i ≠ sign b i → 32*size (P.P a*T*Q.P b) ≤ ε)
    (v : ∀ a b, sign a j ≠ sign b j → 32*size (R.P a*T*Q.P b) ≤ ε)
    (p q : Bool) :
    size (delta (part P i p) (part R j q) T)^2 ≤ 32*(ε/32)^2 := by
  let X := part P i p*T - T*part Q i p
  let Y := part R j q*T - T*part Q j q
  have eq : delta (part P i p) (part R j q) T =
      (part R j q*X - X*part Q j q) - (part P i p*Y - Y*part Q i p) := by
    simp only [delta,X,Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    rw [part_comm Q i j p q]
    abel
  rw [eq]
  apply le_trans (triangle _ _)
  have x := (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (Phase3Gap.Tight.move R Q j q X) 2).trans (mirror_sq p u)
  have y := (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (Phase3Gap.Tight.move P Q i p Y) 2).trans (mirror_sq q v)
  linarith only [x,y]

theorem complement (P : Obs d) (i : J) : part P i false = 1 - part P i true := by
  have e := part_sum P i
  rw [Fintype.sum_bool] at e
  rw [← e]
  abel

theorem same_left (P : Obs d) (i : J) (p : Bool) (B : M d) (X : Rect d k) :
    size (delta (part P i p) B X) = size (delta (part P i true) B X) := by
  cases p with
  | true => rfl
  | false =>
    rw [show delta (part P i false) B X = -delta (part P i true) B X by
      rw [complement]
      simp only [delta,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one]
      abel,Square.size_neg]

theorem same_right (R : Obs d) (j : J) (q : Bool) (A : M d) (X : Rect d k) :
    size (delta A (part R j q) X) = size (delta A (part R j true) X) := by
  cases q with
  | true => rfl
  | false =>
    rw [show delta A (part R j false) X = -delta A (part R j true) X by
      rw [complement]
      simp only [delta,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one]
      abel,Square.size_neg]

def comm (P R : Obs d) (i j : J) (T : Rect d k) :=
  delta (part P i true) (part R j true) T

theorem separate (P R : Obs d) (i j : J) (p q : Bool) (T : Rect d k) (V : M k) :
    size (part R j q * part P i p * T * V - part P i p * part R j q * T * V) =
      size (comm P R i j T * V) := by
  simp only [comm,delta,Matrix.sub_mul,Matrix.mul_assoc]
  have u := (same_left P i p (part R j q) (T*V)).trans
    (same_right R j q (part P i true) (T*V))
  simpa only [delta,Matrix.mul_assoc] using u

#print axioms weighted
#print axioms turn_sq
#print axioms separate
end
end MIPStar.Connes.Phase3Weft
