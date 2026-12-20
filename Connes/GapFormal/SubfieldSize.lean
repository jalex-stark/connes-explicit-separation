import Connes.GapFormal.SubfieldTrace

/-! Dinur/paper/costreuse.tex. A trace-one element supplies a second
basis vector over the fixed field, and nine bits index that field. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Hash
open Signal Wire Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [CharP F 2]

variable [Fintype F] (q : Fintype.card F = 2^18)

open Polynomial
/-- Every element of the fixed field occurs as a trace (sec:reuse). -/
theorem onto : Function.Surjective (tr q) := by
  have u : ∃ x : F, tr q x ≠ 0 := by
    by_contra! h
    have m := root_set (FiniteField.X_pow_card_sub_X_ne_zero F (p:=2^9) (by decide))
      (FiniteField.X_pow_card_sub_X_natDegree_eq F (p:=2^9) (by decide)).le
    have k (x : F) : x^(2^9:ℕ) = x := (kernel q x).mp (h x)
    simp only [eval_sub,eval_pow,eval_X,k,sub_self,filter_true,card_univ,q] at m
    exact (by decide : ¬ (2:ℕ)^18 ≤ 2^9) m
  obtain ⟨x,hx⟩ := u
  intro a
  exact ⟨↑(a/tr q x)*x,by rw [linear,div_mul_cancel₀ _ hx]⟩

/-- A trace-one element gives two coordinates over the fixed subfield (sec:reuse). -/
def split (z : F) (hz : tr q z = 1) : K F × K F ≃ F where
  toFun p := (p.1:F) + p.2*z
  invFun x :=
    (⟨x-tr q x*z,(kernel q _).mp (by rw [sub,linear,hz,mul_one,sub_self])⟩,tr q x)
  left_inv p := by
    have m : tr q ((p.1:F) + p.2*z) = p.2 := by
      rw [add,linear,hz,vanishes,zero_add,mul_one]
    exact Prod.ext (Subtype.ext (by dsimp only; rw [m,add_sub_cancel_right])) m
  right_inv x := sub_add_cancel ..

/-- Equip the fixed subfield with its finite enumeration (sec:reuse). -/
scoped instance fixedFinite (F : Type) [Field F] [CharP F 2] [Fintype F] : Fintype (K F) :=
  Fintype.ofFinite _

include q in
/-- The fixed subfield has exactly 512 elements (sec:reuse). -/
theorem subcard : Fintype.card (K F) = 512 := by
  obtain ⟨z,hz⟩ := onto q 1
  have e := Fintype.card_congr (split q z hz)
  rw [Fintype.card_prod,q] at e
  nlinarith

/-- Index the subfield by the nine-bit alphabet (sec:reuse). -/
def nine (q : Fintype.card F = 2^18) : Nine ≃ K F :=
  Fintype.equivOfCardEq (by rw [subcard q,Fintype.card_fin])

#print axioms onto
#print axioms split
#print axioms subcard
#print axioms nine
end MIPStar.GapFormal.ScalePrice.Hash
