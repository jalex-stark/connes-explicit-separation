import Connes.PinSide.Weights

/-! Charge the first two deviations to two implication failures and a sign mismatch. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open PinScore
open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {A B C T R : H →L[ℂ] H}

theorem rewrite_neg (B C : H →L[ℂ] H) (ψ : H) :
    (1-C) ψ = (1-B) ψ + (B ψ - C ψ) := by
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
  abel

theorem negative (ha : Effect A) (hb : Effect B) (hc : Effect C) (ht : Effect T)
    (at' : Commute A T) (bt : Commute B T) (ψ : H) :
    -2 * dprod ((1-A) (T ψ)) ((1-C) ψ) ≤ 2 * pair (1-A) T ψ +
      pair (1-B) T ψ + mismatch B C ψ := by
  have ha' := compatible' at'
  have hb' := compatible' bt
  have h := weighted ht ((1-A) ψ) ((1-B) ψ)
  rw [← ht.flip,← switch ha'] at h
  have h1 := sand ha.neg ht ha' ψ
  rw [← switch ha'] at h1
  have h2 := sand hb.neg ht hb' ψ
  rw [rewrite_neg B C,dot_add']
  linarith only [h,h1,h2,dot_le ((1-A) (T ψ)) (B ψ-C ψ),
    joint ha.neg ht ha' ψ,consistency hb hc ψ]

theorem positive (hb : Effect B) (hc : Effect C) (ht : Effect T)
    (bt : Commute B T) (ψ : H) :
    2 * dprod ((1-B) (T ψ)) ((1-C) ψ) ≤
      3 * pair (1-B) T ψ + mismatch B C ψ := by
  have h := sand hb.neg ht (compatible' bt) ψ
  rw [← ht.flip,← switch (compatible' bt)] at h
  rw [rewrite_neg B C,dot_add']
  linarith only [h,plus ((1-B) (T ψ)) (B ψ-C ψ),joint hb.neg ht (compatible' bt) ψ,
    consistency hb hc ψ]


#print axioms negative
#print axioms positive
end MIPStar.Connes.PinSide
