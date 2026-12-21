import Deprecated.Connes.Phase3Obstruction.CreditInputs
import Deprecated.Connes.Phase3Obstruction.CreditReserve

/-!
Write h for the square root of the current allowance after subtracting
future charges. Let t be the square root of this step's charge.
The new allowance has square h²+t². Thus the leading product h*t in
the gain estimate costs at most half of that new allowance squared.
The travel bound uses the actual sum of the stepwise upper bounds.
-/
namespace MIPStar.Connes.Phase3Obstruction.Credit
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d n k q e u w z r : ℕ} [NeZero d] {B : Base d} {X : CMatrix d} {a h t v : ℝ}

theorem advance (g : Aggregate.Metered B n (u*t) X)
    (p : Real.sqrt (cost B.G X) ≤ e*h) (j : v^2 = h^2+t^2) (hv : 0 ≤ v)
    (m : 285500*e*u + 2^32*u^2 ≤ w^2) :
    Real.sqrt (cost B.G (Weighted.block B n X)) ≤ w*v := by
  have z : (285500:ℝ)*e*u + 2^32*(u:ℝ)^2 ≤ (w:ℝ)^2 := by exact_mod_cast m
  have b := mul_le_mul_of_nonneg_right p g.pos
  have x := mul_nonneg (show 0 ≤ (e:ℝ)*u by positivity) (sq_nonneg (h-t))
  have y := mul_nonneg (sq_nonneg (u:ℝ)) (sq_nonneg h)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,j]
  linarith only [g.gain,b,x,y,mul_le_mul_of_nonneg_right z
    (show 0 ≤ h^2+t^2 by positivity)]

def route (k q e : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => 86*e + 270000*(level k*q) + route (k-1) q x xs

def runs (k q e z : ℕ) : List ℕ → Bool
  | [] => e == z
  | x::xs => decide (285500*e*(level k*q) + 2^32*(level k*q)^2 ≤ x^2) &&
      runs (k-1) q x z xs

theorem stages (xs : List ℕ) (hi : xs.length ≤ k) (ok : runs k q e z xs = true)
    (s : Saved B n k q (budget r a) h X)
    (he : Real.sqrt (cost B.G X) ≤ e*h)
    (hn : n = 150000) (hr : r ≤ 165) (hq : 1 ≤ q) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a) :
    let Y := (Weighted.block B n ^ xs.length) X
    ∃ v, h ≤ v ∧ Saved B n (k-xs.length) q (budget r a) v Y ∧
      Real.sqrt (cost B.G Y) ≤ z*v ∧ hsNorm (X-Y) ≤ route k q e xs * v := by
  induction xs generalizing X e h k with
  | nil =>
    simp only [runs,beq_iff_eq] at ok
    simp only [List.length_nil,Nat.sub_zero,pow_zero,Module.End.one_apply,sub_self,
      hsNorm_zero,route,Nat.cast_zero,zero_mul]
    exact ⟨h,le_rfl,s,ok ▸ he,le_rfl⟩
  | cons x xs ih =>
    cases k with
    | zero => simp at hi
    | succ k =>
      rw [runs,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨t,y,ht,hy,ty,w,b,u,l,c⟩ := s.consume hp hq (budget_nonneg r ha)
      have g := step u l hn hr ha b hp hu hx
      rw [←Nat.cast_mul] at g
      have m := advance g he w c.pos ok.1
      have a' := sound_block B n
      obtain ⟨v,hv,r',p,d'⟩ := ih (k:=k) (e:=x) (X:=Weighted.block B n X)
        (by simp at hi; exact hi) ok.2 c m (a'.pos hp) (a'.le_one hu) ((a'.hs X).trans hx)
      simp only [List.length_cons,pow_succ,Module.End.mul_apply,Nat.succ_sub_succ_eq_sub]
      refine ⟨v,hy.trans hv,r',p,?_⟩
      apply (triangle _ (Weighted.block B n X) _).trans
      rw [route,Nat.succ_sub_one,Nat.cast_add,Nat.cast_add,Nat.cast_mul 86,
        Nat.cast_mul 270000,Nat.cast_ofNat,Nat.cast_ofNat]
      linarith only [d',g.movement,he,
        mul_le_mul_of_nonneg_left (hy.trans hv) (Nat.cast_nonneg (α:=ℝ) e),
        mul_le_mul_of_nonneg_left (ty.trans hv) (Nat.cast_nonneg (α:=ℝ) (level (k+1)*q))]

#print axioms stages
end MIPStar.Connes.Phase3Obstruction.Credit
