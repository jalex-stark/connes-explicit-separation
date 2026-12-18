module

public import Connes.ClipRead

@[expose] public section
/-! Passing from complementary yes-no tests to involutive signs.
The sign of an active outcome is positive. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Trit
noncomputable section
variable {d k : ℕ} {T X Y Z : Rect d k}
  {P Q : M d} {A B : M k} {a b : ℝ}

theorem reverse (h : Square.Close a X Y) (g : Square.Close b Z T) :
    Square.Close (a+b) (X-Z) (Y-T) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem doubled (h : Square.Close a (X+X) (Y+Y)) (g : a ≤ 2*b) :
    Square.Close b X Y := by
  rw [Square.Close,show X+X-(Y+Y) = X-Y+(X-Y) by abel,Clip.twice] at h
  exact le_of_mul_le_mul_left (h.trans g) (by norm_num)

theorem factor (h : Square.Close a X Y) : Square.Close (2*a) (X+X) (Y+Y) := by
  simpa only [two_mul] using h.add h

/-- The sign is +1 on the range and −1 on its complement. -/
def sign (p : IsStarProjection P) : U d := -Clip.reflect p

theorem sign_val (p : IsStarProjection P) : (sign p).val = P+P-1 := by
  change -(1-(P+P)) = _
  abel

theorem sign_sq (p : IsStarProjection P) : sign p * sign p = 1 := by
  apply Subtype.ext
  change (sign p).val * (sign p).val = 1
  rw [sign_val,sub_mul,one_mul,mul_sub,mul_one,add_mul,mul_add,p.isIdempotentElem.eq]
  abel

theorem sign_other (p : IsStarProjection P) : sign p.one_sub = -sign p := by
  apply Subtype.ext
  change (sign p.one_sub).val = -(sign p).val
  rw [sign_val,sign_val]
  abel

theorem sign_L (p : IsStarProjection P) (T : Rect d k) :
    L (sign p) T = P*T + P*T - T := by
  rw [L,sign_val,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul]

theorem sign_R (q : IsStarProjection A) (T : Rect d k) :
    R (sign q) T = T*A + T*A - T := by
  rw [R,sign_val,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_add]

theorem dual (p : IsStarProjection P) (q : IsStarProjection A)
    (h : Square.Close a (P*T) (T*A)) : Step (2*a) T T (sign p) (sign q) := by
  rw [Step,sign_L,sign_R]
  simpa only [add_zero] using reverse (factor h) (Square.Close.refl T)

theorem add_L (u : U d) (X Y : Rect d k) : L u (X+Y) = L u X + L u Y :=
  Matrix.mul_add _ _ _

theorem sub_L (u : U d) (X Y : Rect d k) : L u (X-Y) = L u X - L u Y :=
  Matrix.mul_sub _ _ _

theorem combine (p : IsStarProjection P) (T : Rect d k) :
    T + L (sign p) T = P*T+P*T := by rw [sign_L]; abel

theorem active_product (q : IsStarProjection Q) (u : IsStarProjection A)
    (h : Square.Close a (P*T) (T*A)) (g : Square.Close b (Q*T) (T*B)) :
    Square.Close (a+b) (Q*(P*T)) (T*B*A) := by
  have w := h.lproj q
  rw [← Matrix.mul_assoc _ T A] at w
  exact w.trans (g.rproj u)

/-- The tested primary and secondary reflections commute on the state. -/
theorem commute (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (v : IsStarProjection B)
    (h : Square.Close (40*a) (P*T) (T*A)) (g : Square.Close (40*a) (Q*T) (T*B))
    (t : Clip.Near T A B a) (n : 0 ≤ a) :
    AtVec T (2048*a) (sign p * sign q) (sign q * sign p) := by
  have k := ((active_product p v g h).trans (show Square.Close (108*a) _ _ from t)).trans
    (active_product q u h g).symm
  have z := factor (factor k)
  rw [AtVec,L_mul,L_mul,sign_L,sign_L,sign_L,sign_L,Square.Close,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_add]
  apply le_trans _ (show 2*(2*(40*a+40*a+108*a+(40*a+40*a))) ≤ 2048*a by linarith)
  rw [Square.Close] at z
  convert z using 2
  abel

theorem restrictive (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (v : IsStarProjection B)
    (h : Square.Close (40*a) (P*T) (T*A)) (g : Square.Close (40*a) (Q*T) (T*B))
    {D : Obs d} (t : Clip.Meet T D A B a) (n : 0 ≤ a) :
    Square.Close (1024*a) (L (sign q) (T+L (sign p) T))
      ((face D 0*T+face D 0*T)+(face D 0*T+face D 0*T)-(P*T+P*T)) := by
  have m := Clip.near_of_meet t u v q g
  have z := ((active_product q u h g).trans
    (show Square.Close (108*a) _ _ from m.flip)).trans (Clip.meet_slot t v).symm
  have w := reverse (factor (factor z)) (Square.Close.refl (P*T+P*T))
  rw [combine,sign_L,Matrix.mul_add]
  exact w.mono (by linarith)

end
end MIPStar.Connes.Cross
