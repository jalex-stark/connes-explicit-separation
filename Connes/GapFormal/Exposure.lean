import Connes.GapFormal.Conditional
import Connes.GapFormal.Lens
import Connes.GapFormal.Penalty

/-! Dinur/paper/costexpose.tex, eq:expbudget. Extract the actual image
component using a dual variable that need not be invertible. -/
noncomputable section
namespace MIPStar.GapFormal.Image

section
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

omit [DecidableEq ι] [DecidableEq τ] in
/-- Evaluate the linear and quadratic terms at the chosen multiple of the range inverse. -/
private lemma evaluate {F : Matrix τ ι ℂ} (R : RangeFactor F)
    (H : Matrix τ ι ℂ) (l : ℝ) :
    let T := l • (R.H * H)
    let B := gram (R.P * H)
    Tᴴ * (Fᴴ * H) = l • B ∧ (Fᴴ * H)ᴴ * T = l • B ∧
      Tᴴ * gram F * T = (l*l) • B := by
  dsimp only
  rw [R.gram_range]
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,← Matrix.mul_assoc,
      ← conjTranspose_mul,← Matrix.mul_assoc F R.H]
    change l • ((R.P * H)ᴴ * H) = _
    rw [conjTranspose_mul,R.starP]
  · rw [Matrix.mul_smul,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc F R.H,← Matrix.mul_assoc]
    rfl
  · rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,conjTranspose_mul,← R.HGram]
    simp only [Matrix.mul_assoc]

variable {K J : Type} {D : K → Op ι} {pos : ∀ t, 0 ≤ D t} {cost : J → Penalty}
  (Q : ImageRule (spectra D pos) cost)

/-- Joint bound on a whole displacement and its orthogonal projection. Taking the projected
tariff gives twice the projected Gram alone. -/
theorem image_cost (u v : K) (R : RangeFactor (matrixAt Q.toRule u))
    (k : J) {l : ℝ} (hl : 0 ≤ l) (hf : (cost k).fee * l ≤ 1) :
    let H := matrixAt Q.toRule u - matrixAt Q.toRule v
    (cost k).b • gram H + l • gram (R.P * H) ≤ (cost k).a • bill Q u v := by
  let H := matrixAt Q.toRule u - matrixAt Q.toRule v
  let B := gram (R.P * H)
  have hB : 0 ≤ B := (posSemidef_conjTranspose_mul_self _).nonneg
  have h : (cost k).fee • ((l*l) • B) ≤ l • B := by
    rw [smul_smul,← mul_assoc]
    exact smul_le_smul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hf hl).trans_eq (one_mul _)) hB
  obtain ⟨h₁,h₂,h₃⟩ := evaluate R H l
  rw [matrixAt_gram] at h₃
  have t := integrated_dual Q u v k (l • (R.H * H))
  dsimp only at t ⊢
  rw [h₁,h₂,h₃,← add_assoc] at t
  exact le_of_add_le_add_right (t.trans (add_le_add_right h _))

/-- The charge is exact on average. Its linear term cancels without any inverse on the kernel of
the conditional mean. -/
theorem bill_average {Ω : Type} [Fintype Ω] (t : K) (u : Ω → K) (w : Ω → ℝ)
    (hs : ∑ i, w i = 1) (hm : mix w (fun i => D (u i)) = D t) :
    mix w (fun i => bill Q (u i) t) =
      mix w (fun i => entropy (D (u i))) - entropy (D t) := by
  have z : (∑ i, w i • (D (u i)-D t)) = 0 := by
    unfold mix at hm
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hm,hs,one_smul,sub_self]
  have hz (p : ℝ) : (∑ i, w i • linearAt (pos t) p (D (u i)-D t)) = 0 := by
    have h : (∑ i, w i • linearAt (pos t) p (D (u i)-D t)) =
        linearAt (pos t) p (∑ i, w i • (D (u i)-D t)) := by
      simp only [linearAt,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        smul_add,Finset.smul_sum,sum_add_distrib,smul_comm p]
    rw [h,z]
    simp [linearAt]
  have ht (i : K) : (∑ j, Q.w j • chargeAt (pos i) (Q.p j)) = entropy (D i) :=
    charge_total Q.toEntropyRule i
  simp only [mix,bill,charge,smul_sub,sum_sub_distrib,ht,← sum_smul,hs,one_smul]
  suffices (∑ i, w i • ∑ j, Q.w j • linearAt (pos t) (Q.p j) (D (u i)-D t)) = 0 by
    rw [this,sub_zero]
  simp only [Finset.smul_sum]
  rw [sum_comm]
  simp_rw [smul_comm (w _),← Finset.smul_sum,hz,smul_zero,sum_const_zero]

end

/-! Dinur/paper/costexpose.tex, lem:exposed. Simultaneous realizations
of all one-sided effects, their conditional means, and all prices. -/
section
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeLift
open Connes.Dinur.BridgeJoin Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {X Y A ι J : Type} [Fintype X] [Fintype A] [Fintype ι] [DecidableEq ι]

/-- The operator-valued cost belongs to a pair of questions, even though the two maps in each
difference each depend on just one question. -/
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
estimates extend to the full Cartesian product. -/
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

end

/-! Apply the matrix bounds
against the untouched factor before adding the two changes. -/
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Matrix Finset

section
open scoped MatrixOrder Kronecker
set_option maxHeartbeats 900000

variable {J : Type} {price : J → Penalty} {d i D d' i' D' : ℝ}

/-- The common charge pays the full and each requested joint estimate. -/
structure Cost (price : J → Penalty) (d i D : ℝ) : Prop where
  full : d ≤ D
  joint : ∀ k (l : ℝ), 0 ≤ l → (price k).fee * l ≤ 1 →
    (price k).b * d + l * i ≤ (price k).a * D

/-- Add two vector cost certificates with the same price family. -/
lemma Cost.add (h : Cost price d i D) (g : Cost price d' i' D') :
    Cost price (d + d') (i + i') (D + D') := by
  refine ⟨add_le_add h.full g.full,fun k l hl hf => ?_⟩
  rw [mul_add,mul_add,mul_add,add_add_add_comm]
  exact add_le_add (h.joint k l hl hf) (g.joint k l hl hf)

variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {M : X → Op ι} {N : Y → Op κ} {e : X → A → Op ι} {f : Y → B → Op κ}
  {p : Y → X → ℝ} {q : X → Y → ℝ} (L : Refinement M e p price)
  (R : Refinement N f q price) (ψ : ι × κ → ℂ)

omit [DecidableEq ι] [DecidableEq κ] in
/-- The state pairing is additive in the left operator. -/
lemma pair_add_left (a b : Op ι) (c : Op κ) : pair ψ (a+b) c = pair ψ a c + pair ψ b c := by
  rw [← sub_eq_iff_eq_add,← pair_sub_l,add_sub_cancel_right]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The state pairing is additive in the right operator. -/
lemma pair_add_right (a : Op ι) (b c : Op κ) : pair ψ a (b+c) = pair ψ a b + pair ψ a c := by
  rw [← sub_eq_iff_eq_add,← pair_sub_r,add_sub_cancel_right]

omit [Fintype Y] [DecidableEq κ] in
/-- Evaluate the left refinement cost against an untouched positive right effect. -/
lemma Refinement.left (x : X) (y : Y) {B : Op κ} (hb : 0 ≤ B) :
    Cost price (pair ψ (gram (L.V x - L.W y)) B)
      (pair ψ (gram ((L.P x).cut * (L.V x - L.W y))) B) (pair ψ (L.D x y) B) := by
  refine ⟨pair_le_l ψ (L.full x y) hb,fun k l hl hf => ?_⟩
  simpa only [pair_add_left,pair_smul_l] using pair_le_l ψ (L.joint x y k l hl hf) hb

omit [Fintype X] [DecidableEq ι] in
/-- Evaluate the right refinement cost against an untouched positive left effect. -/
lemma Refinement.right (x : X) (y : Y) {A : Op ι} (ha : 0 ≤ A) :
    Cost price (pair ψ A (gram (R.V y - R.W x)))
      (pair ψ A (gram ((R.P y).cut * (R.V y - R.W x)))) (pair ψ A (R.D y x)) := by
  refine ⟨pair_le_r ψ ha (R.full y x),fun k l hl hf => ?_⟩
  simpa only [pair_add_right,pair_smul_r] using pair_le_r ψ ha (R.joint y x k l hl hf)

variable [Nonempty X] [Nonempty Y] (G : Game X Y A B)

omit [Nonempty Y] [DecidableEq κ] in
/-- Averaging the left operator charge recovers the left entropy increase. -/
lemma left_mean (S : Refinement M e (leftLaw G) price) :
    avg G (fun x y => pair ψ (S.D x y) (N y)) = leftCost G ψ M N := by
  unfold leftCost
  rw [← reaverage_left G (fun x y => pair ψ (S.D x y) (N y)),
    ← reaverage_left G (fun x y => pair ψ (entropy (M x)) (N y)),← avg_sub]
  congr 1
  funext x y
  simpa only [pair_mix_l,pair_sub_l] using congrArg (fun D => pair ψ D (N y)) (S.mean y)

omit [Nonempty X] [DecidableEq ι] in
/-- Averaging the right operator charge recovers the right entropy increase. -/
lemma right_mean (S : Refinement N f (rightLaw G) price) :
    avg G (fun x y => pair ψ (M x) (S.D y x)) = rightCost G ψ M N := by
  unfold rightCost
  rw [← reaverage_right G (fun x y => pair ψ (M x) (S.D y x)),
    ← reaverage_right G (fun x y => pair ψ (M x) (entropy (N y))),← avg_sub]
  congr 1
  funext x y
  simpa only [pair_mix_r,pair_sub_r] using congrArg (fun D => pair ψ (M x) D) (S.mean x)

end

/-! Both local refinements give
a single vector realization retaining their two complementary image cuts. -/
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 1600000

variable {X Y A B ι κ J : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]

/-- One fresh question pair. The vector norms use the original conditional laws. Measurements and
image projections are functions of local prompts. -/
structure Exposure (G : Game X Y A B) (price : J → Penalty) (U V : Type)
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] where
  P : X → Lens A U
  Q : Y → Lens B V
  z : X → Y → U × V → ℂ
  u : X → U × V → ℂ
  v : Y → U × V → ℂ
  D : X → Y → ℝ
  fix_z : ∀ x y, ((P x).cut ⊗ₖ (Q y).cut) *ᵥ z x y = z x y
  fix_u : ∀ x, ((P x).cut ⊗ₖ (1 : Op V)) *ᵥ u x = u x
  fix_v : ∀ y, ((1 : Op U) ⊗ₖ (Q y).cut) *ᵥ v y = v y
  norm_u : ∀ x, BridgeJoin.sq (u x) = ∑ y, rightLaw G x y * BridgeJoin.sq (z x y)
  norm_v : ∀ y, BridgeJoin.sq (v y) = ∑ x, leftLaw G y x * BridgeJoin.sq (z x y)
  cost : ∀ x y, Cost price
    (BridgeJoin.sq (z x y - u x) + BridgeJoin.sq (z x y - v y))
    (BridgeJoin.sq (((P x).cut ⊗ₖ (Q y).cut) *ᵥ (z x y - u x)) +
      BridgeJoin.sq (((P x).cut ⊗ₖ (Q y).cut) *ᵥ (z x y - v y))) (D x y)

variable {G : Game X Y A B} {price : J → Penalty}
  {M : X → Op ι} {N : Y → Op κ} {e : X → A → Op ι} {f : Y → B → Op κ}
  (L : Refinement M e (leftLaw G) price) (R : Refinement N f (rightLaw G) price)
  (ψ : ι × κ → ℂ)

/-- Tensor the factors. The conditional means use the same isometries. -/
def expose : Exposure G price (Fin L.n) (Fin R.n) where
  P := L.P
  Q := R.P
  z x y := (L.V x ⊗ₖ R.V y) *ᵥ ψ
  u x := (L.V x ⊗ₖ R.W x) *ᵥ ψ
  v y := (L.W y ⊗ₖ R.V y) *ᵥ ψ
  D x y := pair ψ (M x) (R.D y x) + pair ψ (L.D x y) (N y)
  fix_z x y := by rw [mulVec_mulVec,← mul_kronecker_mul,L.fixed,R.fixed]
  fix_u x := by rw [mulVec_mulVec,← mul_kronecker_mul,L.fixed,Matrix.one_mul]
  fix_v y := by rw [mulVec_mulVec,← mul_kronecker_mul,R.fixed,Matrix.one_mul]
  norm_u x := by simp only [sq_factor,L.exact_gram,R.exact_gram,R.cond_gram,pair_mix_r]
  norm_v y := by simp only [sq_factor,L.exact_gram,R.exact_gram,L.cond_gram,pair_mix_l]
  cost x y := by
    have hm : 0 ≤ M x := (posSemidef_conjTranspose_mul_self _).nonneg.trans_eq
      (L.exact_gram x)
    have hn : 0 ≤ N y := (posSemidef_conjTranspose_mul_self _).nonneg.trans_eq
      (R.exact_gram y)
    simp only [← Matrix.sub_mulVec,← tensor_sub_l,← tensor_sub_r,
      mulVec_mulVec,← mul_kronecker_mul,L.fixed,R.fixed,sq_factor,L.exact_gram,R.exact_gram]
    exact (R.right ψ x y hm).add (L.left ψ x y hn)

/-- Recover every actual joint mass, including events finer than the verifier. -/
theorem expose_law (x : X) (y : Y) (a : A) (b : B) :
    pair ((expose L R ψ).z x y) ((L.P x).E a) ((R.P y).E b) = pair ψ (e x a) (f y b) := by
  change pair ((L.V x ⊗ₖ R.V y) *ᵥ ψ) _ _ = _
  rw [pair_factor,L.refine,R.refine]

/-- The realized vector charge averages to the sum of the two entropy costs. -/
theorem expose_cost : avg G (expose L R ψ).D = leftCost G ψ M N + rightCost G ψ M N := by
  change avg G (fun x y => pair ψ (M x) (R.D y x) + pair ψ (L.D x y) (N y)) = _
  rw [avg_add,right_mean ψ G R,left_mean ψ G L,add_comm]

end MIPStar.GapFormal.Image
