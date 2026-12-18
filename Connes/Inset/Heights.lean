module

public import Connes.Inset.Loss
public import Connes.Block.Main

@[expose] public section
/-!
# Conditional centering at a smooth threshold

Adapt the conditional mass calculation of DriftFlow and Block.Stationary
to the hyperbolic tangent. The two marginal costs still agree. Each
reverse correction costs half a second moment at either endpoint.
-/
namespace MIPStar.Connes.Inset

open Matrix Microstate ConnesALT ConnesRound Block Finset
open ConnesDrift (drop)
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d} (Q : Resolution B) {F : Frame A} (W : Weights F)

structure Ledger (E : Type*) [Fintype E] where
  w : E → ℝ
  x : E → ℝ
  y : E → ℝ
  c : E → ℝ
  pos : ∀ i, 0 ≤ w i
  balance : ∑ i, w i * (curve (x i - c i) - curve (y i - c i)) = 0

namespace Ledger

variable {E : Type*} [Fintype E] (f : Ledger E)

/-- Cost of descending in block size ratio. -/
def down : ℝ := ∑ i, f.w i * drop (f.x i) (f.y i)

/-- Cost in the reverse direction. -/
def up : ℝ := ∑ i, f.w i * drop (f.y i) (f.x i)

/-- The new scalar gradient costs eight times the downhill flow. -/
theorem gradient :
    ∑ i, f.w i * (curve (f.x i - f.c i) - curve (f.y i - f.c i))^2 ≤ 8 * f.down := by
  have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (local_square (f.x i) (f.y i) (f.c i)) (f.pos i))
  simp only [mul_add, mul_left_comm (f.w _) (2 : ℝ), mul_left_comm (f.w _) (8 : ℝ),
    sum_add_distrib, ← mul_sum, f.balance, mul_zero, add_zero] at h
  exact h

/-- No square root occurs in the bound on lost squared mass. -/
theorem reverse :
    f.up ≤ 9/8 * f.down + (1/2) * (∑ i, f.w i * curve (f.x i - f.c i)^2) +
      (1/2) * ∑ i, f.w i * curve (f.y i - f.c i)^2 := by
  have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (local_reverse (f.x i) (f.y i) (f.c i)) (f.pos i))
  simp only [mul_add, mul_left_comm (f.w _) (9/8 : ℝ), mul_left_comm (f.w _) (1/2 : ℝ),
    sum_add_distrib, ← mul_sum, f.balance, add_zero] at h
  exact h

end Ledger

/-- Real block value used in the smooth statistic. -/
def level (c : ℝ) (i : W.res.I) := curve (W.height i - c)

/-- Central contraction in A for a specified threshold. -/
def stat (c : ℝ) := W.res.diag (level W c)

theorem stat_norm (c : ℝ) : ‖stat W c‖ ≤ 1 :=
  W.res.diag_norm _ (fun _ => abs_le.mpr (bounded _))

theorem stat_adj (c : ℝ) : (stat W c)ᴴ = stat W c := W.res.diag_adj _

theorem stat_sq (k : Q.I) (c : ℝ) :
    ∑ i, m Q W k i * level W c i ^ 2 = q (stat W c * Q.p k) :=
  (W.res.diag_q _ _).symm

theorem stat_rect (v : M d) (i j : W.res.I) (c : ℝ) :
    W.res.p j * bracket v (stat W c) * W.res.p i =
      (level W c i - level W c j) • (W.res.p j * v * W.res.p i) := by
  rw [bracket, stat, mul_sub, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc v,
    W.res.diag_R, ← Matrix.mul_assoc (W.res.p j) (W.res.diag _), W.res.diag_L,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    ← Matrix.mul_assoc (W.res.p j) v, ← sub_smul]

theorem stat_gradient (v : M d) (c : ℝ) :
    q (bracket v (stat W c)) =
      cost W v (fun i j => (level W c i - level W c j)^2) := by
  rw [← W.res.rectangles W.res, cost]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [stat_rect, q_smul, mul_comm]
    rfl

/-- Conditional flow from the mass of individual noncommuting rectangles. -/
def conditional {v : M d} (hv : Preserves Q v) (k : Q.I) (c : ℝ) :
    Ledger (W.res.I × W.res.I) where
  w e := W.mass (v * Q.p k) e.1 e.2
  x e := W.height e.1
  y e := W.height e.2
  c _ := c
  pos _ := q_pos _
  balance := by
    rw [Fintype.sum_prod_type]
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr ((marginal_costL Q W hv k (level W c)).trans
      (marginal_costR Q W hv k (level W c)).symm)

theorem gradient_local {v : M d} (hv : Preserves Q v) (k : Q.I) (c : ℝ) :
    q (bracket (v * Q.p k) (stat W c)) ≤
      8 * cost W (v * Q.p k) (fun i j => drop (W.height i) (W.height j)) := by
  rw [stat_gradient]
  have h := (conditional Q W hv k c).gradient
  simp only [Ledger.down,Fintype.sum_prod_type] at h
  exact h

theorem reverse_local {v : M d} (hv : Preserves Q v) (k : Q.I) (c : ℝ) :
    cost W (v * Q.p k) (fun i j => drop (W.height j) (W.height i)) ≤
      9/8 * cost W (v * Q.p k) (fun i j => drop (W.height i) (W.height j)) +
      q (stat W c * Q.p k) := by
  have h := (conditional Q W hv k c).reverse
  simp only [Ledger.up,Ledger.down,Fintype.sum_prod_type] at h
  have hl : cost W (v * Q.p k) (fun i _ => level W c i ^ 2) = q (stat W c * Q.p k) :=
    (marginal_costL Q W hv k _).trans (stat_sq Q W k c)
  have hr : cost W (v * Q.p k) (fun _ j => level W c j ^ 2) = q (stat W c * Q.p k) :=
    (marginal_costR Q W hv k _).trans (stat_sq Q W k c)
  rw [show q (stat W c * Q.p k) = 1/2 * q (stat W c * Q.p k) + 1/2 * q (stat W c * Q.p k) by ring,
    ← add_assoc, ← hr]
  conv_rhs => lhs; rhs; rw [hr, ← hl]
  exact h

end
end MIPStar.Connes.Inset
