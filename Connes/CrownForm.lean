module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section
/-! CROWN §2, FINITE2 (4). A quadratic estimate for a pair of averages at
characteristic nineteen. We will apply it to a finite array of matrices. -/
namespace MIPStar.Connes.Crown

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A possibly degenerate real inner product, useful also in empty dimensions. -/
structure Form (E : Type*) [AddCommGroup E] [Module ℝ E] where
  dot : E → E → ℝ
  flip : ∀ x y, dot x y = dot y x
  add : ∀ x y z, dot (x+y) z = dot x z + dot y z
  scale : ∀ (r : ℝ) x y, dot (r • x) y = r * dot x y
  pos : ∀ x, 0 ≤ dot x x

namespace Form

variable (b : Form E)

theorem add' (x y z : E) : b.dot x (y+z) = b.dot x y + b.dot x z := by
  rw [b.flip, b.add, b.flip y, b.flip z]

theorem sub (x y z : E) : b.dot (x-y) z = b.dot x z - b.dot y z := by
  rw [eq_sub_iff_add_eq, ← b.add, sub_add_cancel]

theorem sub' (x y z : E) : b.dot x (y-z) = b.dot x y - b.dot x z := by
  rw [b.flip, b.sub, b.flip y, b.flip z]

theorem scale' (r : ℝ) (x y : E) : b.dot x (r • y) = r * b.dot x y := by
  rw [b.flip, b.scale, b.flip y]

theorem square (a : ℝ) (x y : E) :
    0 ≤ a^2 * b.dot x x - 2*a*b.dot x y + b.dot y y := by
  have h := b.pos (a • x - y)
  rw [b.sub, b.sub', b.sub', b.scale, b.scale', b.scale, b.scale', b.flip y x] at h
  linarith only [h]

/-- Self-adjoint idempotent. The additive law is needed only for the centered input. -/
structure Projection (P : E → E) : Prop where
  adj : ∀ x y, b.dot (P x) y = b.dot x (P y)
  idem : ∀ x, P (P x) = P x
  diff : ∀ x y, P (x-y) = P x - P y

variable {b} {P Q Z : E → E}

theorem Projection.energy (h : b.Projection P) (x : E) :
    b.dot (P x) (P x) = b.dot x (P x) := by rw [h.adj, h.idem]

theorem Projection.nonneg (h : b.Projection P) (x : E) :
    0 ≤ b.dot x (P x) := (h.energy x) ▸ b.pos (P x)

theorem Projection.residual (h : b.Projection P) (x : E) :
    b.dot (x-P x) (x-P x) = b.dot x (x-P x) := by
  rw [b.sub, b.sub' (P x), h.energy, b.flip (P x) x, sub_self, sub_zero]

/-- The two conditional expectations have squared angle at most 1/19
away from the constant functions. -/
theorem angle (p : b.Projection P) (q : b.Projection Q) (z : b.Projection Z)
    (x : E) (hid : Q (P (Q x)) = (1/19 : ℝ) • (Q x - Z (Q x))) :
    b.dot (P x + Q x) (P x + Q x) ≤
      (79/64) * b.dot x (P x + Q x) := by
  have h : b.dot (P (Q x)) (P (Q x)) ≤ (1/19)*b.dot (Q x) (Q x) := by
    rw [p.energy, ← show b.dot (Q x) (Q (P (Q x))) = b.dot (Q x) (P (Q x))
          by rw [← q.adj, q.idem], hid, b.scale', b.sub']
    linarith only [z.nonneg (Q x)]
  have k := b.square (15/64) (P x) (P (Q x))
  rw [← p.adj (P x) (Q x), p.idem] at k
  rw [b.add, b.add', b.add', b.add', ← p.energy, ← q.energy, b.flip (Q x) (P x)]
  linarith only [k, h, b.pos (Q x)]

private theorem centered (p : b.Projection P) (q : b.Projection Q) (z : b.Projection Z)
    (x : E) (hid : Q (P (Q x)) = (1/19 : ℝ) • (Q x - Z (Q x))) :
    49/64 * b.dot x (x - P x + (x - Q x)) ≤
      b.dot (x - P x + (x - Q x)) (x - P x + (x - Q x)) := by
  let y := P x + Q x
  have h : b.dot y y ≤ (79/64) * b.dot x y := angle p q z x hid
  have t := b.square (79/64) x y
  have key : x - P x + (x - Q x) = (2 : ℝ) • x - y := by
    rw [two_smul]
    unfold y
    abel
  rw [key, b.sub, b.sub', b.sub', b.sub', b.scale, b.scale', b.scale,
    b.scale', b.flip y x]
  linarith only [h, t]

/-- Two-projection polynomial inequality. The common term is a constant array,
and the displayed formula is needed only on the input minus that array. -/
theorem pair_gap (p : b.Projection P) (q : b.Projection Q) (z : b.Projection Z)
    (x a : E) (hp : P a = a) (hq : Q a = a)
    (hid : Q (P (Q (x-a))) = (1/19 : ℝ) • (Q (x-a) - Z (Q (x-a)))) :
    49/64 * b.dot x (x - P x + (x - Q x)) ≤
      b.dot (x - P x + (x - Q x)) (x - P x + (x - Q x)) := by
  have h := centered p q z (x-a) hid
  rw [p.diff, q.diff, hp, hq, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h
  have u : b.dot a (x - P x + (x - Q x)) = 0 := by
    rw [b.add', b.sub', b.sub', ← p.adj, ← q.adj, hp, hq]
    ring
  rwa [b.sub, u, sub_zero] at h

end Form

#print axioms Form.pair_gap

end MIPStar.Connes.Crown
