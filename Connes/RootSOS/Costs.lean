module

public import Connes.RootSOS.Spec
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! KAZHDAN.md §2. Errors of signed commutators for a bi-invariant pseudometric.
We require neither separation nor the triangle inequality for any operator norm. -/

namespace MIPStar.Connes.RootSOS

variable {G : Type*} [Group G]

/-- Only the distance laws used by the certificate. -/
structure Cost (G : Type*) [Group G] where
  dist : G → G → ℝ
  refl (a : G) : dist a a = 0
  symm (a b : G) : dist a b = dist b a
  tri (a b c : G) : dist a c ≤ dist a b + dist b c
  left (a b c : G) : dist (a * b) (a * c) = dist b c
  right (a b c : G) : dist (b * a) (c * a) = dist b c

namespace Cost

variable (D : Cost G) {ε : ℝ}

/-- Distance at most ε. -/
def Near (ε : ℝ) (a b : G) : Prop := D.dist a b ≤ ε

theorem inv (x y : G) : D.dist x⁻¹ y⁻¹ = D.dist x y := by
  rw [← D.left y, ← D.right x, inv_mul_cancel_right, mul_inv_cancel, one_mul, D.symm]

theorem conj (a b c : G) : D.dist (a * b * a⁻¹) (a * c * a⁻¹) = D.dist b c := by
  rw [D.right, D.left]

theorem comm_dist (a b : G) : D.dist (a⁻¹ * b * a) b = D.dist (comm a b) 1 := by
  rw [← D.left a (a⁻¹ * b * a), ← mul_assoc a,
    mul_inv_cancel_left, D.symm, comm,
    ← D.right a⁻¹ (a * b) (b * a), mul_inv_cancel_right, ← D.right b⁻¹, mul_inv_cancel]

theorem comm_dist_inv (a b : G) :
    D.dist (a⁻¹ * b⁻¹ * a) b⁻¹ = D.dist (comm a b) 1 := by
  rw [← D.inv (a⁻¹ * b⁻¹ * a) b⁻¹, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv,
    ← mul_assoc, D.comm_dist]

/-- Inverting either generator costs at most twice the unsigned tolerance. Inverting
both costs at most three times. These estimates have no dimension dependence. -/
theorem signed_bounds {x y z : G} (h : Laws (D.Near ε) x y z) :
    D.dist (comm x y⁻¹) z⁻¹ ≤ 2 * ε ∧
    D.dist (comm x⁻¹ y) z⁻¹ ≤ 2 * ε ∧
    D.dist (comm x⁻¹ y⁻¹) z ≤ 3 * ε := by
  rcases h with ⟨a, b, c⟩
  unfold Near at a b c
  have hi (u v : G) : D.dist (u⁻¹ * v * u) (u⁻¹ * z⁻¹ * u) = D.dist v z⁻¹ := by
    rw [D.right, D.left]
  have hu : D.dist (comm x y)⁻¹ z⁻¹ ≤ ε := by rw [D.inv]; exact c
  refine ⟨?_, ?_, ?_⟩
  · rw [show comm x y⁻¹ = y⁻¹ * (comm x y)⁻¹ * y by unfold comm; group]
    have t := D.tri (y⁻¹ * (comm x y)⁻¹ * y) (y⁻¹ * z⁻¹ * y) z⁻¹
    rw [hi, D.comm_dist_inv] at t
    linarith
  · rw [show comm x⁻¹ y = x⁻¹ * (comm x y)⁻¹ * x by unfold comm; group]
    have t := D.tri (x⁻¹ * (comm x y)⁻¹ * x) (x⁻¹ * z⁻¹ * x) z⁻¹
    rw [hi, D.comm_dist_inv] at t
    linarith
  · rw [show comm x⁻¹ y⁻¹ = x⁻¹ * (y⁻¹ * comm x y * y) * x by unfold comm; group]
    have t := D.tri (x⁻¹ * (y⁻¹ * comm x y * y) * x) (x⁻¹ * z * x) z
    rw [D.right, D.left, D.comm_dist] at t
    have t' := D.tri (y⁻¹ * comm x y * y) (y⁻¹ * z * y) z
    rw [D.right, D.left, D.comm_dist] at t'
    linarith

/-- Uniform form of the sign-change estimates. -/
theorem signed {x y z : G} (e : 0 ≤ ε) (h : Laws (D.Near ε) x y z) :
    Signed (D.Near (3 * ε)) x y z := by
  obtain ⟨p,n,t⟩ := D.signed_bounds h
  rcases h with ⟨a,b,c⟩
  unfold Near at a b c
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, t⟩ <;> unfold Near <;> linarith

/-- Any signed law automatically propagates to a product with a common prefix and suffix. -/
theorem context (p a b t : G) :
    D.dist (p * a * t) (p * b * t) = D.dist a b := by rw [D.right, D.left]

end Cost
end MIPStar.Connes.RootSOS
