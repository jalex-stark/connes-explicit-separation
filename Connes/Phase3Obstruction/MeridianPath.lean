import Connes.Phase3Obstruction.MeridianAdvance

/-! Adapt LumenPath to the joint cyclic geometry of the shear group. -/
namespace MIPStar.Connes.Phase3Obstruction.Meridian
def route (k q e : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => 34*e + 46700*(level k*q) + route (k-1) q x xs
end MIPStar.Connes.Phase3Obstruction.Meridian

namespace MIPStar.Connes.Phase3Obstruction.Meridian.Wind
open Prism (energy)
open Lumen.Paid (Saved)

open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d n k q e u w z r : ℕ} [NeZero d] {B : Base d} {X : CMatrix d} {a h t v b : ℝ}

open Solar (rate)

def runs (initial : Bool) (k q e z : ℕ) : List ℕ → Bool
  | [] => e == z
  | x::xs => decide (Meridian.pass initial e (level k*q) x) && runs false (k-1) q x z xs

theorem stages {initial : Bool} (xs : List ℕ) (hi : xs.length ≤ k) (ok : Meridian.Wind.runs initial k q e z xs = true)
    (s : Saved B n k q (budget r a) b X)
    (hb : b^2 = h^2 + 15/16*v^2) (hh : 0 ≤ h)
    (he : Real.sqrt (energy B X) ≤ e*h)
    (hl : initial = true ∨ Real.sqrt (cost B.powers X) ≤ rate k*↑(level k*q)*h)
    (hn : n = 15000) (hr : r ≤ 123) (hq : 1 ≤ q) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a) :
    let Y := (Weighted.block B n ^ xs.length) X
    ∃ l y, h ≤ l ∧ y^2 = l^2 + 15/16*v^2 ∧ Saved B n (k-xs.length) q (budget r a) y Y ∧
      Real.sqrt (energy B Y) ≤ z*l ∧
      (initial = true ∧ xs = [] ∨ Real.sqrt (cost B.powers Y) ≤ rate (k-xs.length)*↑(level (k-xs.length)*q)*l) ∧
      hsNorm (X-Y) + 34*e*l ≤ 34*e*h + Meridian.route k q e xs * l := by
  induction xs generalizing initial X e h b k with
  | nil =>
    simp only [Meridian.Wind.runs,beq_iff_eq] at ok
    simp only [List.length_nil,Nat.sub_zero,pow_zero,Module.End.one_apply,sub_self,
      hsNorm_zero,Meridian.route,Nat.cast_zero,zero_mul,zero_add,add_zero]
    exact ⟨h,b,le_rfl,hb,s,ok ▸ he,Or.imp_left (fun e => ⟨e,True.intro⟩) hl,le_rfl⟩
  | cons x xs ih =>
    cases k with
    | zero => simp at hi
    | succ k =>
      rw [Meridian.Wind.runs,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨t,y,ht,_,_,w,c₀,u,c⟩ := Lumen.Paid.consume s hp hq
      obtain ⟨a₁,b₁,u₁,g⟩ := Solar.Step.step u hn hr ha c₀ hp hu hx
      rw [←Nat.cast_mul] at g
      let p := Real.sqrt (h^2+t^2)
      have p₀ : 0 ≤ p := Real.sqrt_nonneg _
      have p₁ : p^2 = h^2+t^2 := Real.sq_sqrt (by positivity)
      have p₂ : h ≤ p := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg t])
      have p₃ : t ≤ p := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg h])
      have p₄ : y^2 = p^2+15/16*v^2 := by linarith only [hb,w,p₁]
      have h₀ : Solar.Paid.first B n X ≤ (↑(level (k+1)*q)*t)^2 := by
        rw [Nat.cast_mul]
        linarith only [u,Solar.Paid.lastPos B n ((sound_block B n).pos hp),sq_nonneg (budget r a)]
      rw [show rate (k+1) = 10 by simp [Solar.rate]] at hl
      have m := Meridian.Wind.advance g h₀ he p₁ p₀ hh hl ok.1
      have a' := sound_block B n
      obtain ⟨j,o,hj,eq,r',d,g₀,d'⟩ := ih (initial:=false) (k:=k) (e:=x) (X:=Weighted.block B n X)
        (by simp at hi; exact hi) ok.2 c p₄ p₀ m (.inr (Solar.Wind.rateAfter g ht p₃)) (a'.pos hp) (a'.le_one hu) ((a'.hs X).trans hx)
      simp only [List.length_cons,pow_succ,Module.End.mul_apply,Nat.succ_sub_succ_eq_sub]
      refine ⟨j,o,p₂.trans hj,eq,r',d,.inr (g₀.resolve_left (fun f => Bool.false_ne_true f.1)),?_⟩
      rw [Meridian.route,Nat.succ_sub_one,Nat.cast_add,Nat.cast_add,Nat.cast_mul 34,
        Nat.cast_mul 46700,Nat.cast_ofNat,Nat.cast_ofNat]
      linarith only [triangle X (Weighted.block B n X) ((Weighted.block B n ^ xs.length) (Weighted.block B n X)),
        d',Meridian.Energy.movement g.base h₀,he,mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) x),
        mul_le_mul_of_nonneg_left (p₃.trans hj) (Nat.cast_nonneg (α:=ℝ) (level (k+1)*q))]

#print axioms stages
end MIPStar.Connes.Phase3Obstruction.Meridian.Wind
