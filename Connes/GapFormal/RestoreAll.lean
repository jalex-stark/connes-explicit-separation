import Connes.GapFormal.DecodeModes

/-! costdirections.tex. Interpolation on any prescribed set of parameters (sec:directions). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Wire Curve Finset Polynomial
open scoped Polynomial Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

variable {F I J : Type} [Field F] {n m : ℕ}
open SumTest

namespace SumTest.Degree

section
variable {f g : F → F}

/-- Degrees multiply under composition of represented functions. -/
lemma compose (h : Degree n f) (e : Degree m g) :
    Degree (n*m) (fun t => f (g t)) := by
  obtain ⟨p,hp,r⟩ := h
  obtain ⟨q,hq,s⟩ := e
  exact ⟨p.comp q,natDegree_comp_le.trans (Nat.mul_le_mul hp hq),
    fun t => by rw [eval_comp,s,r]⟩

/-- The identity function has degree at most one. -/
lemma identity : Degree 1 (fun x : F => x) := ⟨X,natDegree_X.le,fun _ => eval_X⟩

variable [Fintype I] (E : I ↪ F)

/-- Value of a Lagrange basis polynomial at the requested parameter. -/
def coeffAt (x : F) (i : I) := (Lagrange.basis univ E i).eval x

/-- Interpolate from a prescribed set of distinct parameter values. -/
lemma interp (h : Degree n f) (k : n < Fintype.card I) (x : F) :
    f x = ∑ i, f (E i)*coeffAt E x i := by
  obtain ⟨p,hp,r⟩ := h
  have e : p.degree < ↑(#(univ : Finset I)) :=
    degree_le_natDegree.trans_lt (by rw [card_univ]; exact_mod_cast hp.trans_lt k)
  have z := congrArg (fun q : F[X] => q.eval x)
    (Lagrange.eq_interpolate E.injective.injOn e)
  simpa only [Lagrange.interpolate_apply,eval_finset_sum,eval_mul,eval_C,r,coeffAt] using z

/-- Bound the degree of each Lagrange coefficient function. -/
lemma coeff_degree (i : I) : Degree (Fintype.card I-1) (fun x => coeffAt E x i) :=
  ⟨Lagrange.basis univ E i,by
    rw [Lagrange.natDegree_basis E.injective.injOn (mem_univ _),card_univ],fun _ => rfl⟩

end

/-! Propagate a degree constraint from a unisolvent set. -/
section
variable [Fintype I] (E : I ↪ F)

/-- Propagate a degree bound from the interpolating slices to every slice (sec:directions). -/
theorem propagate (f : F → F → F) (p : ∀ t, Degree n (fun y => f y t))
    (k : n < Fintype.card I) (a : ∀ i, Degree m (f (E i))) (y : F) :
    Degree m (f y) := by
  have r : f y = fun t => ∑ i, f (E i) t*coeffAt E y i :=
    funext fun t => interp E (p t) k y
  rw [r]
  exact Degree.sum (v:=fun i t => f (E i) t*coeffAt E y i)
    (fun i => (a i).mul (Degree.const 0 _))

/-- Account for the degree increase from substituting one polynomial path (sec:directions). -/
lemma step (E : Fin (n+1) ↪ F) (f : F → F → F) (g : F → F)
    (h : ∀ t, Degree n (f t)) (hg : Degree m g) {d : ℕ}
    (a : ∀ y, Degree d (fun t => f t y)) :
    Degree (d+n*m) (fun t => f t (g t)) := by
  have r : (fun t => f t (g t)) = fun t => ∑ i, f t (E i)*coeffAt E (g t) i :=
    funext fun t => interp E (h t) (by rw [Fintype.card_fin]; omega) _
  rw [r]
  refine Degree.sum (v:=fun i t => f t (E i)*coeffAt E (g t) i) (fun i => (a _).mul ?_)
  have k := coeff_degree E i
  rw [Fintype.card_fin,Nat.add_sub_cancel] at k
  exact k.compose hg

end

/-! Substitute univariate paths in individually bounded functions (sec:directions). -/
variable [DecidableEq I]

/-- Require a uniform degree bound along each coordinate axis. -/
def axes (n : ℕ) (f : (I → F) → F) : Prop :=
  ∀ (i : I) (x : I → F), Degree n (fun t => f (Function.update x i t))

variable (E : Fin (n+1) ↪ F) {f : (I → F) → F}
include E

/-- Bound the substituted degree by the number of varying coordinates. -/
lemma substitute_aux (h : axes n f) (S : Finset I) (x : F → I → F)
    (g : ∀ i, Degree m (fun t => x t i)) (u : ∀ i, i ∉ S → ∀ t, x t i = x 0 i) :
    Degree (#S*(n*m)) (fun t => f (x t)) := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have e : ∀ t, x t = x 0 := fun t => funext fun i => u i (notMem_empty _) t
    simp only [e]
    exact Degree.const _ _
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_mul]
    have a (y : F) : Degree (#S*(n*m)) (fun t => f (Function.update (x t) i y)) := by
      refine ih (fun t => Function.update (x t) i y) ?_ ?_
      · intro j
        by_cases r : j = i
        · subst j; simp only [Function.update_self]; exact Degree.const _ _
        simp only [Function.update_of_ne r]
        exact g j
      · intro j r t
        by_cases k : j = i
        · subst j; simp
        simp only [Function.update_of_ne k]
        exact u j (by simp [r,k]) t
    simpa only [Function.update_eq_self] using step E
      (fun t y => f (Function.update (x t) i y)) (fun t => x t i)
      (fun t => h i (x t)) (g i) a

/-- Substitute polynomial paths in all coordinate positions. -/
theorem substitute [Fintype I] (h : axes n f) (x : F → I → F)
    (g : ∀ i, Degree m (fun t => x t i)) :
    Degree (Fintype.card I*(n*m)) (fun t => f (x t)) := by
  simpa only [card_univ] using substitute_aux E h univ x g
    (fun i hi => False.elim (hi (mem_univ _)))

end SumTest.Degree

/-! In a direction basis, every coordinate has slope degree ≤ 17. -/
namespace Codes

section
open Module

/-- A linear functional on the direction path has degree at most seventeen in slope
(sec:directions). -/
lemma dual_path (l : Dual F (Point F)) (x : Point F) (t : F) :
    Degree 17 (fun s => l (x+t • direction s)) := by
  have k : Degree 17 (fun s => l (direction s)) :=
    ⟨poly (n:=17) (weights l),poly_degree _,fun s => (eval_dir l s).symm⟩
  simp only [map_add,map_smul,smul_eq_mul]
  exact (Degree.const 17 (l x)).add ((Degree.const 0 t).mul k)

variable [Fintype F] (a : Fin 18 ↪ F) (f : Point F → F)

/-- Bound the degree along the slope variable by 4284 (sec:directions). -/
theorem slope_degree (h : ∀ x i, Degree 14 (fun t => f (x+t • direction (a i))))
    (x : Point F) (t : F) :
    Degree 4284 (fun s => f (x+t • direction s)) := by
  have e : Degree.axes 14 (fun z => f (chart a z)) := by
    intro i z
    convert h (chart a (Function.update z i 0)) i using 1
    funext r
    exact congrArg f (patch a z i r)
  let E : Fin 15 ↪ F := (Fin.castLEEmb (by decide : 15 ≤ 18)).trans a
  let path := fun s => (chart a).symm (x+t • direction s)
  have k (i : Fin 18) : Degree 17 (fun s => path s i) :=
    dual_path ((LinearMap.proj i).comp (chart a).symm.toLinearMap) x t
  have d := Degree.substitute E e path k
  simpa only [path,LinearEquiv.apply_symm_apply,Fintype.card_fin] using d

end

/-! costdirections.tex, restoring all directions by interpolation in the slope. -/
variable [Fintype F]

/-- Retaining more than 17·18·14 directions suffices without an agreement premise
(sec:directions). -/
theorem restore (S : Finset F) (k : 4284 < #S) (f : Point F → F)
    (h : ∀ s ∈ S, ∀ x, Degree 14 (fun t => f (x+t • direction s))) : Legal f := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 18) ≤ Fintype.card S by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  let E : S ↪ F := ⟨Subtype.val,Subtype.val_injective⟩
  intro x s
  have p (t : F) := slope_degree (a.trans E) f (fun y i => h _ (a i).prop y) x t
  exact Degree.propagate E (fun d u => f (x+u • direction d)) p
    (by rw [Fintype.card_coe]; exact k) (fun i => h _ i.prop x) s

end Codes

end MIPStar.GapFormal.ScalePrice
