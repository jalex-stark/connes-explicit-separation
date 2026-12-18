module

public import Connes.SevenSpec
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section
/-! A real signed permutation model of anticommuting involutions.
For each index the lamp toggles all strictly higher coordinates and uses its
own coordinate for the central sign. A free group coordinate makes the family
covariant without requiring the group to preserve the arbitrary total order. -/
namespace MIPStar.ConnesLamp

open Equiv ConnesSeven
open scoped Classical
noncomputable section

variable {I G : Type} [LinearOrder I] [Group G]

/-- Flags and one sign bit. -/
abbrev Bits (I : Type) := (I → Bool) × Bool

/-- An action of a Clifford generator on the flags. -/
def toggle (i : I) (s : Bits I) : Bits I :=
  (fun j => if i < j then !(s.1 j) else s.1 j, if s.1 i then !s.2 else s.2)

/-- Central involution on the flags. -/
def negBit (s : Bits I) : Bits I := (s.1, !s.2)

theorem toggle_twice (i : I) (s : Bits I) : toggle i (toggle i s) = s := by
  rcases s with ⟨f,b⟩
  refine Prod.ext (funext fun j => ?_) ?_
  · by_cases h : i < j <;> simp [toggle,h]
  · cases h : f i <;> simp [toggle,h]

theorem toggle_neg (i : I) (s : Bits I) : toggle i (negBit s) = negBit (toggle i s) := by
  rcases s with ⟨f,b⟩
  cases h : f i <;> simp [toggle,negBit,h]

/-- Distinct indices anticommute. This is the use of the order on I. -/
theorem anti {i j : I} (ne : i ≠ j) (s : Bits I) :
    toggle i (toggle j s) = negBit (toggle j (toggle i s)) := by
  rcases s with ⟨f,b⟩
  refine Prod.ext (funext fun k => ?_) ?_
  · by_cases h : i < k <;> by_cases u : j < k <;> simp [toggle,negBit,h,u]
  · rcases lt_or_gt_of_ne ne with h|h
    · cases t : f i <;> cases u : f j <;> simp [toggle,negBit,t,u,h,h.not_gt]
    · cases t : f i <;> cases u : f j <;> simp [toggle,negBit,t,u,h,h.not_gt]

/-- The extra G coordinate is translated on the left. -/
abbrev Point (G I : Type) := G × Bits I

/-- Permutation representation of the acting group. -/
def reg (G I : Type) [Group G] : G →* Perm (Point G I) where
  toFun g := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl _)
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp [mul_assoc]

/-- Global change of sign. -/
def sign (G I : Type) : Perm (Point G I) where
  toFun s := (s.1, negBit s.2)
  invFun s := (s.1, negBit s.2)
  left_inv s := by simp [negBit]
  right_inv s := by simp [negBit]

theorem sign_sq (G I : Type) : sign G I * sign G I = 1 := by
  apply Equiv.ext
  intro s
  change (s.1, negBit (negBit s.2)) = s
  simp [negBit]

theorem sign_ne (I : Type) : sign G I ≠ 1 := by
  intro h
  have e := congrArg (fun f : Perm (Point G I) => (f (1,fun _ => false,false)).2.2) h
  exact Bool.noConfusion (show true = false from e)

omit [LinearOrder I] in
theorem reg_sign (g : G) : reg G I g * sign G I = sign G I * reg G I g := rfl

variable (π : G →* Perm I)

/-- Read the flag indexed by the transported point. -/
def light (i : I) : Perm (Point G I) where
  toFun s := (s.1, toggle (π s.1⁻¹ i) s.2)
  invFun s := (s.1, toggle (π s.1⁻¹ i) s.2)
  left_inv s := by simp only [toggle_twice, Prod.mk.eta]
  right_inv s := by simp only [toggle_twice, Prod.mk.eta]

theorem light_sq (i : I) : light π i * light π i = 1 := by
  apply Equiv.ext
  intro s
  change (s.1, toggle (π s.1⁻¹ i) (toggle (π s.1⁻¹ i) s.2)) = s
  rw [toggle_twice]

theorem light_sign (i : I) :
    light π i * sign G I = sign G I * light π i := by
  apply Equiv.ext
  intro s
  exact congrArg (Prod.mk s.1) (toggle_neg (π s.1⁻¹ i) s.2)

/-- Covariance holds even when no ordering of the orbit is preserved. -/
theorem covariant (g : G) (i : I) :
    ad (reg G I g) (light π i) = light π (π g i) := by
  apply Equiv.ext
  intro s
  change (g * (g⁻¹ * s.1), toggle (π (g⁻¹ * s.1)⁻¹ i) s.2) =
    (s.1, toggle (π s.1⁻¹ (π g i)) s.2)
  rw [mul_inv_cancel_left, mul_inv_rev, inv_inv, map_mul, Perm.mul_apply]

/-- Distinct transported labels give the central sign in every fibre. -/
theorem light_anti {i j : I} (h : i ≠ j) :
    light π i * light π j = sign G I * (light π j * light π i) := by
  apply Equiv.ext
  intro s
  have ne := (π s.1⁻¹).injective.ne h
  exact congrArg (Prod.mk s.1) (anti ne s.2)

/-- For a moved label the marked commutator has square exactly the sign. -/
theorem marked (g : G) (i : I) (h : π g i ≠ i) :
    ck (reg G I g) (light π i) ^ 2 = sign G I := by
  have e : (light π i)⁻¹ = light π i := inv_eq_of_mul_eq_one_right (light_sq π i)
  rw [formula, ← show ad (reg G I g) (light π i) =
    reg G I g * light π i * (reg G I g)⁻¹ from rfl, covariant, e, pow_two]
  nth_rw 1 [light_anti π h]
  rw [mul_assoc (sign G I), mul_assoc (light π i), ← mul_assoc (light π (π g i)),
    light_sq, one_mul, light_sq, mul_one]

#print axioms anti
#print axioms covariant
#print axioms light_anti
#print axioms marked
#print axioms sign_ne

end
end MIPStar.ConnesLamp
