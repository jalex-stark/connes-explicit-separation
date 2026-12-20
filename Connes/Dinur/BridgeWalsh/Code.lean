import Connes.Dinur.BridgeWalsh.Reduction

/-! Private resampling of unused parts of an independently uniform question. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeWalsh
open MIPStar.Connes.Dinur.BridgePath
open Finset
open scoped Classical

/-- Given the old input, locally generate the rest of the full string.
The last field certifies the resulting joint law. -/
structure Code (U X : Type) [Fintype U] [Fintype X] where
  read : U → X
  weight : X → U → ℝ
  nn : ∀ x u, 0 ≤ weight x u
  total : ∀ x, ∑ u, weight x u = 1
  law : ∀ F : X → U → ℝ, (∑ x, unif x * ∑ u, weight x u * F x u) =
    ∑ u, unif u * F (read u) u

namespace Code
variable {U X Y V : Type} [Fintype U] [Fintype X] [Fintype Y] [Fintype V]

def same (U : Type) [Fintype U] : Code U U where
  read u := u
  weight x u := if x = u then 1 else 0
  nn _ _ := by split <;> simp
  total _ := by simp
  law _ := by simp

def first (X V : Type) [Fintype X] [Fintype V] [Nonempty V] : Code (X × V) X where
  read := Prod.fst
  weight x u := if x = u.1 then unif u.2 else 0
  nn _ _ := by split; exact unif_nn _; exact le_rfl
  total _ := by simp [Fintype.sum_prod_type, unif_total]
  law F := by
    simp only [Fintype.sum_prod_type, ite_mul, zero_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single x]
    · simp [unif, Fintype.card_prod, Finset.mul_sum, mul_comm, mul_assoc]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp

def reindex (C : Code U X) (e : V ≃ U) : Code V X where
  read v := C.read (e v)
  weight x v := C.weight x (e v)
  nn x v := C.nn x (e v)
  total x := (e.sum_comp (C.weight x)).trans (C.total x)
  law F := by
    have h := C.law (fun x u => F x (e.symm u))
    have hs (x : X) := e.sum_comp (fun u => C.weight x u * F x (e.symm u))
    have hr := e.sum_comp (fun u => unif u * F (C.read u) (e.symm u))
    simp only [Equiv.symm_apply_apply] at hs hr
    simp_rw [hs]
    rw [h, ← hr]
    simp [unif, Fintype.card_congr e]

def second (V X : Type) [Fintype V] [Fintype X] [Nonempty V] : Code (V × X) X :=
  (first X V).reindex (Equiv.prodComm V X)

def of_uniform [Nonempty X] (f : U → X)
    (hf : ∀ x, (∑ u, if f u = x then unif u else 0) = unif x) : Code U X where
  read := f
  weight x u := (Fintype.card X : ℝ) * (if f u = x then unif u else 0)
  nn _ _ := mul_nonneg (by positivity) (by split; exact unif_nn _; exact le_rfl)
  total x := by
    rw [← Finset.mul_sum, hf, unif, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  law F := by
    have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.mul_sum, unif]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single (f u)]
    · rw [if_pos rfl, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp

theorem independent (C : Code U X) (D : Code U Y) (F : X → Y → U → U → ℝ) :
    (∑ x, ∑ y, unif x * unif y * ∑ s, C.weight x s * ∑ t, D.weight y t * F x y s t) =
      ∑ s, unif s * ∑ t, unif t * F (C.read s) (D.read t) s t := by
  have swap (x : X) :
      (∑ y, unif y * ∑ s, C.weight x s * ∑ t, D.weight y t * F x y s t) =
        ∑ s, C.weight x s * ∑ t, unif t * F x (D.read t) s t := by
    simp only [Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    have h := congrArg (fun a => C.weight x s * a) (D.law (fun y t => F x y s t))
    simpa only [Finset.mul_sum, mul_left_comm (C.weight x s) (unif _)] using h
  simp_rw [mul_assoc (unif _) (unif _), ← Finset.mul_sum, swap]
  exact C.law (fun x s => ∑ t, unif t * F x (D.read t) s t)

end Code
#print axioms Code.independent
#print axioms Code.of_uniform
end MIPStar.Connes.Dinur.BridgeWalsh
