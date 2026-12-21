import Deprecated.Connes.Phase3Obstruction.SharpSchedule

/-!
Use only one quarter of the incoming allowance for the energy
recurrence. Keep the remaining 15/16 of its square untouched.
Remember the first travel contribution at its own scale. No new
charges or operators enter the estimate.
-/
namespace MIPStar.Connes.Phase3Obstruction.Separate
open Credit (Saved)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 940000
set_option maxRecDepth 12000
variable {d n k q e u w z r : ℕ} [NeZero d] {B : Base d} {X : CMatrix d} {a h t v b : ℝ}

theorem stages (xs : List ℕ) (hi : xs.length ≤ k) (ok : Sharp.runs k q e z xs = true)
    (s : Saved B n k q (budget r a) b X)
    (hb : b^2 = h^2 + 15/16*v^2) (hh : 0 ≤ h)
    (he : Real.sqrt (cost B.G X) ≤ e*h)
    (hn : n = 150000) (hr : r ≤ 165) (hq : 1 ≤ q) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a) :
    let Y := (Weighted.block B n ^ xs.length) X
    ∃ l y, h ≤ l ∧ y^2 = l^2 + 15/16*v^2 ∧ Saved B n (k-xs.length) q (budget r a) y Y ∧
      Real.sqrt (cost B.G Y) ≤ z*l ∧
      hsNorm (X-Y) + 72*e*l ≤ 72*e*h + Sharp.route k q e xs * l := by
  induction xs generalizing X e h b k with
  | nil =>
    simp only [Sharp.runs,beq_iff_eq] at ok
    simp only [List.length_nil,Nat.sub_zero,pow_zero,Module.End.one_apply,sub_self,
      hsNorm_zero,Sharp.route,Nat.cast_zero,zero_mul,zero_add,add_zero]
    exact ⟨h,b,le_rfl,hb,s,ok ▸ he,le_rfl⟩
  | cons x xs ih =>
    cases k with
    | zero => simp at hi
    | succ k =>
      rw [Sharp.runs,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨t,y,ht,_,_,w,c₀,u,l,c⟩ := s.consume hp hq (budget_nonneg r ha)
      have g := Sharp.step u l hn hr ha c₀ hp hu hx
      rw [←Nat.cast_mul] at g
      let p := Real.sqrt (h^2+t^2)
      have p₀ : 0 ≤ p := Real.sqrt_nonneg _
      have p₁ : p^2 = h^2+t^2 := Real.sq_sqrt (by positivity)
      have p₂ : h ≤ p := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg t])
      have p₃ : t ≤ p := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg h])
      have p₄ : y^2 = p^2+15/16*v^2 := by linarith only [hb,w,p₁]
      have m := Sharp.advance g he p₁ p₀ ok.1
      have a' := sound_block B n
      obtain ⟨j,o,hj,eq,r',d,d'⟩ := ih (k:=k) (e:=x) (X:=Weighted.block B n X)
        (by simp at hi; exact hi) ok.2 c p₄ p₀ m (a'.pos hp) (a'.le_one hu) ((a'.hs X).trans hx)
      simp only [List.length_cons,pow_succ,Module.End.mul_apply,Nat.succ_sub_succ_eq_sub]
      refine ⟨j,o,p₂.trans hj,eq,r',d,?_⟩
      rw [Sharp.route,Nat.succ_sub_one,Nat.cast_add,Nat.cast_add,Nat.cast_mul 72,
        Nat.cast_mul 255000,Nat.cast_ofNat,Nat.cast_ofNat]
      linarith only [triangle X (Weighted.block B n X) ((Weighted.block B n ^ xs.length) (Weighted.block B n X)),
        d',g.movement,he,mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) x),
        mul_le_mul_of_nonneg_left (p₃.trans hj) (Nat.cast_nonneg (α:=ℝ) (level (k+1)*q))]

#print axioms stages
end MIPStar.Connes.Phase3Obstruction.Separate
