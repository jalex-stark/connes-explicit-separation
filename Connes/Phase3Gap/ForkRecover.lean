import Connes.Phase3Gap.ForkCost
import Connes.Phase3Gap.BlendRows

/-! A single dilation recovers both kinds of hidden sign. For any
question only one of the error bounds is needed. -/
namespace MIPStar.Connes.Phase3Gap.Fork
open Blend
open Branch
open Square Matrix AltPort Finset Weft Phase3Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {code : Bay.Code l (m+t)} {z : Fin t → Fin m × J} {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

variable (g : s.Valid c) (good : Bay.valid (play s c) code)
  (u : Weft.Trial (Bay.play (play s c) code) T ε)

def answer (x : Fin l ⊕ Fin t) : POVM I (Fin d) :=
  Sum.elim (fun v => average (measurement _ (Bay.complete good u.P v)) (measurement _ (full good u.P v)))
    (fun i => average (measurement _ (operator_sum g u.P (.inr i)))
      (measurement _ (flipped_sum g u.P (.inr i)))) x

def balanced (ht : size T = 1) : QStrategy (Fin n) (Fin m) I I (Fin d) (Fin k) where
  ψ := Trit.vec T
  norm_ψ := Trit.normalized ht
  alice x := answer g good u (s.restore x)
  bob y := measurement _ (transpose_sum (u.Q (Fin.castAdd t y)))

def corr (x : Fin l ⊕ Fin t) (y : Fin m) (a b : I) : ℝ :=
  Sum.elim (fun v => prob code u.P v a T ((u.Q (Fin.castAdd t y)).P b))
    (fun i => entry s u.P (.inr i) a T ((u.Q (Fin.castAdd t y)).P b)) x

theorem equal (ht : size T = 1) (x : Fin n) (y : Fin m) (a b : I) :
    (balanced g good u ht).corr x y a b = corr u (s.restore x) y a b := by
  unfold QStrategy.corr
  simp only [balanced]
  cases e : s.restore x with
  | inl i => exact half_probability _ _ _ _
  | inr i => exact half_probability _ _ _ _

theorem retained (good : Bay.valid (play s c) code) (u : Weft.Trial (Bay.play (play s c) code) T ε)
    (x : Fin l) (y : Fin m) (h : y ∈ c.choices (s.origin x)) :
    (∑ a, ∑ b, if c.check (s.origin x) y a b then 0 else corr u (.inl x) y a b) ≤ (37*ε/32)^2 := by
  have r := bound good u x _ (s.known c x y h)
  have test (a b : I) : (play s c).check x (Fin.castAdd t y) a b = c.check (s.origin x) y a b :=
    (old s c x y a b).trans (s.compare c x y h a b)
  simp_rw [test] at r
  exact r

theorem total_loss (g : s.Valid c) (cert : ready s c z) (check : safe s c code z)
    (good : Bay.valid (play s c) code) (u : Weft.Trial (Bay.play (play s c) code) T ε)
    (ht : size T = 1) (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) :
    (∑ a, ∑ b, if c.check x y a b then 0 else (balanced g good u ht).corr x y a b)
      ≤ (37*ε/32)^2 := by
  simp_rw [equal]
  have de := g.covers x
  cases w : s.restore x with
  | inl i =>
    rw [w] at de
    rw [← de] at h ⊢
    exact retained good u i y h
  | inr i =>
    rw [w] at de
    rw [← de]
    exact (row_cost g cert check u i y).trans (by linarith only [sq_nonneg ε])

theorem recover (g : s.Valid c) (cert : ready s c z) (check : safe s c code z) (good : Bay.valid (play s c) code) (u : Weft.Trial (Bay.play (play s c) code) T ε) (ht : size T = 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (37*ε/16)) := by
  obtain ⟨D,K,_,_,Y,P,Q,e,hp,hq,r⟩ := Dilate.rectangular (balanced g good u ht)
  have p := u.pos
  refine ⟨D,K,Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y h a b mask _ cond
  rw [show 37*ε/16/2 = 37*ε/32 by ring]
  apply Square.restricted _ (by positivity) a b mask cond
  unfold Energy.Budget
  change (∑ i, ∑ j, if c.check x y i j then 0 else size (P x i*Y*Q y j)^2) ≤ _
  apply le_trans _ (total_loss g cert check good u ht x y h)
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact r x y i j

open Crown in
theorem forces {C : ℝ} {b : ℕ} (g : s.Valid c) (cert : ready s c z) (check : safe s c code z) (good : Bay.valid (play s c) code)
    (read : Point.Reading c C) (hc : 37*C ≤ 16*2^b) : Point.Forces (Bay.play (play s c) code) b := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := recover g cert check good u ht
  apply read q w
  have a := mul_le_mul_of_nonneg_right hc u.pos
  refine le_trans (b:=2^b*ε) (by linarith only [a]) ?_
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

#print axioms row_cost
#print axioms recover
#print axioms forces
end
end MIPStar.Connes.Phase3Gap.Fork
