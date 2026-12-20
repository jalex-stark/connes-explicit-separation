import Connes.GapFormal.DualGrid

/-! Dinur/paper/costdirections.tex. A relation of highest weight w
gives a relation on just the monomials of weight w. Their coefficient
functionals detect every one separately. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Polynomial
open scoped Polynomial

open Adjacent
variable (E : Fin 15 ↪ F)

variable (c : Exponent → F)

/-- At the chosen maximal weight only terms of exactly that weight can contribute
(sec:directions). -/
lemma weighted (w : ℕ) (h : ∀ a, c a ≠ 0 → order a ≤ w) (x : Point F) (a : Exponent) :
    Highest w ((if order a = w then c a else 0)*mono a x)
      (fun t => c a*label a (dilate x t)) := by
  by_cases e : c a = 0
  · simp only [e,ite_self,zero_mul]
    exact ⟨0,by simp,by simp,fun _ => by simp⟩
  rcases (h a e).eq_or_lt with hw|hw
  · rw [if_pos hw,← hw]
    exact (leading a x).scale _
  · rw [if_neg hw.ne,zero_mul]
    exact ((leading a x).scale (c a)).raise hw

variable [Fintype F] (q : Fintype.card F = 2^18)
include E q
/-- Use the highest weight and dual grid functionals to rule out a nontrivial label relation
(sec:directions). -/
theorem no_relation (h : ∀ x, ∑ a, c a*label a x = 0) (b : Exponent) : c b = 0 := by
  by_contra hb
  let u := univ.filter fun a => c a ≠ 0
  have he : u.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ b,hb⟩⟩
  obtain ⟨j,hj,max⟩ := exists_max_image u order he
  have mx (a) (ha : c a ≠ 0) : order a ≤ order j := max a (mem_filter.mpr ⟨mem_univ _,ha⟩)
  let d := fun a => if order a = order j then c a else 0
  have r (x : Point F) : ∑ a, d a*mono a x = 0 := by
    have t := Highest.sum (a:=fun a => d a*mono a x)
      (f:=fun a t => c a*label a (dilate x t)) (weighted c (order j) mx x)
    exact t.vanish (by rw [q]; exact order_lt j) (fun t => h _)
  have z := unique_mono E r j
  simp only [d,if_true] at z
  exact (mem_filter.mp hj).2 z

#print axioms weighted
#print axioms no_relation
end MIPStar.GapFormal.ScalePrice.Codes
