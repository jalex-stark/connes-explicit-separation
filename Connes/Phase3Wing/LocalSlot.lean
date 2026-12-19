import Connes.Phase3Wing.Localized
import Connes.Phase3Wing.Tint

/-! One old slot and one newly activated slot give a partial
comparison on the old frame. Keep independent prices on their two
mirrors. -/
namespace MIPStar.Connes.Phase3Wing.Localized
open Square Matrix AltPort Trit Clip Cross Scene Balance Foil
noncomputable section
variable {d k w n t : ℕ} {δ : ℝ} {T : Rect d k}
  {Q Q' : Clip.Bits w k} {g : Registers T Q δ} {F : Scene g}
  {p q r : Pin w} {P R : M d} {B C : M k} {X : Obs d}
  {i j : J} {S : U d} {x : I}
set_option maxHeartbeats 1750000
set_option maxRecDepth 32768

theorem branch (g : Registers T Q δ) (a : IsStarProjection P) (b : IsStarProjection B)
    (m : Square.Close (40*(644*δ)) (P*T) (T*B))
    (h : Meet T X (Clip.read Q p) B δ)
    (u : Meet T X (Clip.read Q p) (Clip.read Q q) δ) :
    Bond T (g.u p) (g.u q) (Cross.sign a) (310184*δ) ∧
    AtVec T (413000*δ) (g.u p * Cross.sign a) (Cross.sign a * g.u p) := by
  have v := Tint.joint (g:=g) a b m h u
  exact ⟨v.1,v.2.mono (by linarith only [g.nonneg])⟩

theorem both (g : Registers T Q δ)
    (a : IsStarProjection P) (b : IsStarProjection B)
    (c : IsStarProjection R) (e : IsStarProjection C)
    (m : Square.Close (40*(644*δ)) (P*T) (T*B))
    (l : Square.Close (40*(644*δ)) (R*T) (T*C))
    (h : Meet T X (Clip.read Q p) B δ) (u : Meet T X (Clip.read Q p) C δ) :
    Bond T (g.u p) (Cross.sign a) (Cross.sign c) (620000*δ) ∧
    AtVec T (413000*δ) (g.u p * Cross.sign a) (Cross.sign a * g.u p) := by
  have y := Foil.restrictive (g.left_proj p) a (Clip.proj Q _) b (g.agree p) m h
  have z := Foil.restrictive (g.left_proj p) c (Clip.proj Q _) e (g.agree p) l u
  have v := Foil.commute (g.left_proj p) a (Clip.proj Q _) b (g.agree p) m h
  exact ⟨(y.trans z.symm).mono (by linarith only [g.nonneg]),
    v.mono (by linarith only [g.nonneg])⟩

theorem sign_flipped (g : Registers T Q δ) (s : Fin w)
    (v : AtVec T (413000*δ) (g.u (s,1)*S) (S*g.u (s,1))) :
    AtVec T (413000*δ) (g.u (s,0)*S) (S*g.u (s,0)) := by
  rw [show g.u (s,1) = -(g.u (s,0)) from g.flipped (s,0),neg_prod,prod_neg] at v
  simpa only [neg_neg] using v.neg

theorem Goes.raise (h : Goes F S i x n) (e : n ≤ t) : Goes F S i x t :=
  At.mono h (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) g.nonneg)

theorem collect (e : i ≠ j) (a : Goes F S i 0 n) (b : Goes F S i 1 n)
    (c : Goes F S i 2 n) (d : Goes F S i 3 n) :
    Slide T (2*(n*δ+9216*δ)) (g.u (F.addr j,0)) S true := by
  have h : ∀ x, At F S x (adj x i) (n*δ) := by
    intro x
    fin_cases x
    · exact a
    · exact b
    · exact c
    · exact d
  apply Balance.combine F
  intro x
  apply (F.orientation x j S).mp
  rw [AtVec,Square.L_mul,L_neg,Square.L_mul]
  have k := h x j
  rw [Scene.turn _ _ e] at k
  exact k.of_negative.trans ((Square.Close.L (F.eigen x j) S).neg.symm)

theorem lift {a b : Fin w} {α : ℝ}
    (z : Registers T Q' (644*δ)) (e : Q a = Q' a)
    (h : Slide T α (g.u (a,0)) (z.u (b,0)) true) :
    Slide T (α+206240*δ) (z.u (a,0)) (z.u (b,0)) true := by
  have l : Registers.v Q (a,0) = Registers.v Q' (a,0) := by
    apply Subtype.ext
    simp only [Registers.v,sign_val,Clip.read,e]
  have p := g.mirrored (a,0)
  rw [l] at p
  have r := (z.mirrored (a,0)).same p
  have n := r.right (z.mirrored (b,0))
  have m := (r.left (z.u (b,0))).symm.neg
  rw [Slide,twist,if_pos rfl] at h ⊢
  exact ((n.trans h).trans m).mono (by linarith only)

#print axioms branch
#print axioms both
#print axioms lift
end
end MIPStar.Connes.Phase3Wing.Localized
