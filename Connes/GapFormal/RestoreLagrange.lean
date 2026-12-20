import Connes.GapFormal.DecodeModes

/-! costdirections.tex. Interpolation on any prescribed set of parameters. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Wire Curve Finset Polynomial
open scoped Polynomial Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F I J : Type} [Field F] {n m : ℕ}
open SumTest


namespace SumTest.Degree
variable {f g : F → F}

/-- Degrees multiply under composition of represented functions (sec:directions). -/
lemma compose (h : Degree n f) (e : Degree m g) :
    Degree (n*m) (fun t => f (g t)) := by
  obtain ⟨p,hp,r⟩ := h
  obtain ⟨q,hq,s⟩ := e
  exact ⟨p.comp q,natDegree_comp_le.trans (Nat.mul_le_mul hp hq),
    fun t => by rw [eval_comp,s,r]⟩

/-- The identity function has degree at most one (sec:directions). -/
lemma identity : Degree 1 (fun x : F => x) := ⟨X,natDegree_X.le,fun _ => eval_X⟩

variable [Fintype I] (E : I ↪ F)

/-- Value of a Lagrange basis polynomial at the requested parameter (sec:directions). -/
def coeffAt (x : F) (i : I) := (Lagrange.basis univ E i).eval x

/-- Interpolate from a prescribed set of distinct parameter values (sec:directions). -/
lemma interp (h : Degree n f) (k : n < Fintype.card I) (x : F) :
    f x = ∑ i, f (E i)*coeffAt E x i := by
  obtain ⟨p,hp,r⟩ := h
  have e : p.degree < ↑(#(univ : Finset I)) :=
    degree_le_natDegree.trans_lt (by rw [card_univ]; exact_mod_cast hp.trans_lt k)
  have z := congrArg (fun q : F[X] => q.eval x)
    (Lagrange.eq_interpolate E.injective.injOn e)
  simpa only [Lagrange.interpolate_apply,eval_finset_sum,eval_mul,eval_C,r,coeffAt] using z

/-- Bound the degree of each Lagrange coefficient function (sec:directions). -/
lemma coeff_degree (i : I) : Degree (Fintype.card I-1) (fun x => coeffAt E x i) :=
  ⟨Lagrange.basis univ E i,by
    rw [Lagrange.natDegree_basis E.injective.injOn (mem_univ _),card_univ],fun _ => rfl⟩

#print axioms compose
#print axioms interp
end SumTest.Degree
end MIPStar.GapFormal.ScalePrice
