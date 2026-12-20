import Connes.GapFormal.RestoreLagrange

/-! costdirections.tex. Propagate a degree constraint from a unisolvent set. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Wire Curve Finset Polynomial
open scoped Polynomial Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F I J : Type} [Field F] {n m : ℕ}
open SumTest


namespace SumTest.Degree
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

#print axioms propagate
#print axioms step
end SumTest.Degree
end MIPStar.GapFormal.ScalePrice
