import Connes.GapFormal.RestoreSubstitute

/-! costdirections.tex. In a direction basis, every coordinate has slope degree ≤ 17. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Wire Curve Finset Polynomial
open scoped Polynomial Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F I J : Type} [Field F] {n m : ℕ}
open SumTest


namespace Codes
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

#print axioms slope_degree
end Codes
end MIPStar.GapFormal.ScalePrice
