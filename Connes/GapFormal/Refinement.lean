import Connes.GapFormal.Lens
import Connes.GapFormal.ImageCost
import Connes.GapFormal.Refine

/-! Dinur/paper/costexpose.tex, lem:exposed. Simultaneous realizations
of all one-sided effects, their conditional means, and all prices. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeLift
open Connes.Dinur.BridgeJoin Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {X Y A ι J : Type} [Fintype X] [Fintype A] [Fintype ι] [DecidableEq ι]

/-- The operator-valued cost belongs to a pair of questions, even though the two maps in each
difference each depend on just one question (lem:exposed). -/
structure Refinement (E : X → Op ι) (e : X → A → Op ι) (w : Y → X → ℝ)
    (price : J → Penalty) where
  n : ℕ
  V : X → Matrix (Fin n) ι ℂ
  W : Y → Matrix (Fin n) ι ℂ
  P : X → Lens A (Fin n)
  D : X → Y → Op ι
  exact_gram : ∀ x, gram (V x) = E x
  cond_gram : ∀ y, gram (W y) = mix (w y) E
  refine : ∀ x a, (V x)ᴴ * (P x).E a * V x = e x a
  fixed : ∀ x, (P x).cut * V x = V x
  mean : ∀ y, mix (w y) (fun x => D x y) =
    mix (w y) (fun x => entropy (E x)) - entropy (mix (w y) E)
  full : ∀ x y, gram (V x - W y) ≤ D x y
  joint : ∀ x y k (l : ℝ), 0 ≤ l → (price k).fee * l ≤ 1 →
    (price k).b • gram (V x - W y) + l • gram ((P x).cut * (V x - W y)) ≤
      (price k).a • D x y

/-- The mean cost identity holds even when the law has missing edges. The pointwise upper
estimates extend to the full Cartesian product (lem:exposed). -/
theorem refinement [Nonempty A] [Fintype Y] [Fintype J] (price : J → Penalty)
    (E : X → Op ι) (e : X → A → Op ι) (w : Y → X → ℝ)
    (hw : ∀ y x, 0 ≤ w y x) (hs : ∀ y, ∑ x, w y x = 1)
    (he : ∀ x a, 0 ≤ e x a) (ht : ∀ x, ∑ a, e x a = E x) :
    Nonempty (Refinement E e w price) := by
  have hE (x : X) : 0 ≤ E x := (sum_nonneg fun _ _ => he x _).trans_eq (ht x)
  let D : X ⊕ Y → Op ι := Sum.elim E (fun y => mix (w y) E)
  have hD : ∀ i, 0 ≤ D i := by
    rintro (x | y)
    · exact hE x
    · exact mix_nn (hw y) E hE
  obtain ⟨Q⟩ := image_rule (spectra D hD) price
  let F := matrixAt Q.toRule
  have hF : ∀ i, gram (F i) = D i := matrixAt_gram Q.toRule
  obtain ⟨L⟩ := BridgePVM.dilation (Option A) (Fin Q.n × ι) (Fin Q.n × ι)
  let R := fun x => Classical.choice (range_factor (F (.inl x)))
  choose P hP hfix gramP using fun x => realize L (R x) (e x) (he x)
    ((ht x).trans (hF (.inl x)).symm)
  refine ⟨⟨L.n, fun x => L.W * F (.inl x),fun y => L.W * F (.inr y),
    P,fun x y => bill Q (.inl x) (.inr y),?_,?_,hP,hfix,?_,?_,?_⟩⟩
  · intro x
    rw [gram_comp L.iso,hF]
    rfl
  · intro y
    rw [gram_comp L.iso,hF]
    rfl
  · intro y
    exact bill_average Q (.inr y) Sum.inl (w y) (hs y) rfl
  · intro x y
    rw [← Matrix.mul_sub,gram_comp L.iso]
    exact full_cost Q (.inl x) (.inr y)
  · intro x y k l hl hf
    rw [← Matrix.mul_sub,gram_comp L.iso,gramP]
    exact image_cost Q (.inl x) (.inr y) (R x) k hl hf

#print axioms refinement
end MIPStar.GapFormal.Image
