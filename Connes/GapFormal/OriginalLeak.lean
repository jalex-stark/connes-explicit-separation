import Connes.GapFormal.BatchFloor

/-! Dinur/paper/costweighted.tex eq:jointM with the replacements of
costreuse.tex. Keep the operator square after averaging all questions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq

section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Leakage
open Wire Hash

variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

/-- Applying an operator average gives the average of the images. -/
lemma apply_mix (p : Draw A) (T : A → Op ι) (u : ι → ℂ) :
    mix p.w T *ᵥ u = p.mean (fun i => T i *ᵥ u) := by
  simp only [mix,sum_mulVec,smul_mulVec,Draw.mean]

namespace Scan
open Curve
variable [DecidableEq ι] [Field F] (S : Scan F ι) (u : ι → ℂ)
  (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Report failure effect at a fixed batch question. -/
def missAt (t : Batch F) := S.loss (member b.slots t) (b.hash t.2.2) (Q t)

/-- I−B_h for a hidden slot and a full batch response. -/
def miss := mix (bunch F b.law).w (S.missAt b Q)

/-- Upper bound the mean bill while retaining the square of the mean failure. -/
lemma ceiling (g : ∀ t, S.free (Q t)) :
    S.due u b ≤ numerator * ip u (S.miss b Q *ᵥ u) - 4*N₂ (S.miss b Q *ᵥ u) := by
  let p := bunch F b.law
  have h : S.due u b ≤ p.E (fun t => numerator * ip u (S.missAt b Q t *ᵥ u)
      - 4*N₂ (S.missAt b Q t *ᵥ u)) :=
    p.mono fun t => S.debt_bound u _ _ _ (g t)
  rw [p.sub,p.scale,p.scale] at h
  refine h.trans ?_
  rw [miss,apply_mix,Draw.mean_ip]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (p.jensen _) (by norm_num))

/-- Costreuse numerator, 12-slot factor, prism domination and three collision factors. Valid on
every input, including unnormalized ones. -/
theorem joint (g : ∀ t, S.free (Q t)) (m : Masks F) (h : m.Fits b) :
    denominator*S.amount u ≤ numerator*ip u (S.miss b Q *ᵥ u) - 4*N₂ (S.miss b Q *ᵥ u) :=
  (S.floor u b m h).trans (S.ceiling u b Q g)

end Scan

end Leakage

/-! Operator order used in Dinur/paper/costweighted.tex eq:bothC
and eq:jointM. The real quadratic forms are tested on every vector. -/
namespace Channel
open Wire Hash Leakage

variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

section
variable {R S : Op ι}

/-- A Hermitian operator is positive if its real quadratic forms are nonnegative. -/
lemma from_forms (h : Rᴴ = R) (g : ∀ u, 0 ≤ ip u (R *ᵥ u)) : 0 ≤ R := by
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h
  intro u
  refine Complex.nonneg_iff.mpr ⟨g u,?_⟩
  have e : star u ⬝ᵥ R *ᵥ u = star (star u ⬝ᵥ R *ᵥ u) := by
    calc
      _ = star (star (R *ᵥ u) ⬝ᵥ u) := star_dotProduct ..
      _ = _ := by rw [star_mulVec,h,← dotProduct_mulVec]
  have d := congrArg Complex.im e
  rw [Complex.star_def,Complex.conj_im] at d
  linarith

/-- Compare Hermitian operators by testing all quadratic forms. -/
lemma form_le (h : Rᴴ = R) (k : Sᴴ = S)
    (g : ∀ u, ip u (R *ᵥ u) ≤ ip u (S *ᵥ u)) : R ≤ S := by
  apply sub_nonneg.mp
  apply from_forms (by rw [conjTranspose_sub,k,h])
  intro u
  rw [sub_mulVec,ip_sub_r]
  exact sub_nonneg.mpr (g u)

/-- Operator order implies order of the real quadratic forms. -/
lemma to_forms (h : R ≤ S) (u : ι → ℂ) : ip u (R *ᵥ u) ≤ ip u (S *ᵥ u) := by
  have e := (Complex.nonneg_iff.mp
    ((sub_nonneg.mpr h).posSemidef.dotProduct_mulVec_nonneg u)).1
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re] at e
  exact sub_nonneg.mp e

variable [DecidableEq ι]

/-- The quadratic form of a Hermitian square is a squared norm. -/
lemma form_sq (h : Rᴴ = R) (u : ι → ℂ) : ip u (R^2 *ᵥ u) = N₂ (R *ᵥ u) := by
  rw [sq_gram,Bridge.gram,h,pow_two]

/-- The square of a Hermitian operator is positive. -/
lemma sq_pos (h : Rᴴ = R) : 0 ≤ R^2 :=
  (HS.gram_nn R).trans_eq (by rw [h,pow_two])

omit [DecidableEq ι] in
/-- Conjugation preserves positive semidefiniteness. -/
lemma sand_nn (h : 0 ≤ R) (A : Op ι) : 0 ≤ Aᴴ*R*A :=
  (h.posSemidef.conjTranspose_mul_mul_same A).nonneg

omit [DecidableEq ι] in
/-- A Hermitian sandwich preserves positive semidefiniteness. -/
lemma self_nn (h : 0 ≤ R) (hs : Sᴴ = S) : 0 ≤ S*R*S := by
  simpa only [hs] using sand_nn h S

/-- Squaring a positive contraction can only decrease it. -/
lemma sq_contr (h : 0 ≤ R) (hu : R ≤ 1) : R^2 ≤ R := by
  have he := ((Commute.one_right R).sub_right (Commute.refl R)).mul_nonneg h
    (sub_nonneg.mpr hu)
  rw [Matrix.mul_sub,Matrix.mul_one,← pow_two] at he
  exact sub_nonneg.mp he

end

/-! Real matrix expectations in Dinur/paper/costweighted.tex.
The law is always the same Draw used for scalar expectations (sec:weighted). -/
variable (p : Draw A) (R S : A → Op ι)

omit [Fintype ι] in
/-- Matrix expectation distributes over addition. -/
lemma m_add : mix p.w (fun a => R a + S a) = mix p.w R + mix p.w S := by
  simp only [mix,smul_add,sum_add_distrib]

omit [Fintype ι] in
/-- Matrix expectation distributes over subtraction. -/
lemma m_sub : mix p.w (fun a => R a - S a) = mix p.w R - mix p.w S := by
  simp only [mix,smul_sub,sum_sub_distrib]

omit [Fintype ι] in
/-- A common real factor passes through the expectation. -/
lemma m_scale (r : ℝ) : mix p.w (fun a => r • R a) = r • mix p.w R := by
  simp only [mix,Finset.smul_sum,smul_comm r]

omit [Fintype ι] in
/-- The expectation of a constant matrix is that matrix. -/
lemma m_const (D : Op ι) : mix p.w (fun _ => D) = D := by
  rw [mix,← Finset.sum_smul,p.total,one_smul]

omit [Fintype ι] in
/-- A mean of Hermitian matrices is Hermitian. -/
lemma m_herm (h : ∀ a, (R a)ᴴ = R a) : (mix p.w R)ᴴ = mix p.w R := by
  simp only [mix,conjTranspose_sum,conjTranspose_smul,star_trivial,h]

/-- Pull a common left factor out of the matrix mean. -/
lemma m_left (D : Op ι) : mix p.w (fun a => D*R a) = D*mix p.w R := by
  simp only [mix,Matrix.mul_sum,Matrix.mul_smul]

/-- Pull a common right factor out of the matrix mean. -/
lemma m_right (D : Op ι) : mix p.w (fun a => R a*D) = mix p.w R*D := by
  simp only [mix,Matrix.sum_mul,Matrix.smul_mul]

/-- Expectation preserves pointwise operator order. -/
lemma m_mono {R S : A → Op ι} (h : ∀ a, R a ≤ S a) : mix p.w R ≤ mix p.w S :=
  sum_le_sum fun x _ => smul_le_smul_of_nonneg_left (h x) (p.pos x)

omit [Fintype ι] in
/-- Pointwise equality gives equality of the matrix means. -/
lemma m_cong {R S : A → Op ι} (h : ∀ a, R a = S a) : mix p.w R = mix p.w S :=
  congrArg _ (funext h)

omit [Fintype ι] in
/-- Exchange the two finite matrix expectations. -/
lemma m_flip (q : Draw B) (T : A → B → Op ι) :
    mix p.w (fun a => mix q.w (T a)) = mix q.w (fun b => mix p.w (fun a => T a b)) := by
  simp only [mix,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [mul_comm]

omit [Fintype ι] in
/-- Commute matrix expectation with a finite sum. -/
lemma m_sum (T : A → B → Op ι) :
    mix p.w (fun a => ∑ b, T a b) = ∑ b, mix p.w (fun a => T a b) :=
  (mix_sum _ _).symm

omit [Fintype ι] in
/-- Average a scalar multiple of a fixed operator. -/
lemma m_point (f : A → ℝ) (D : Op ι) :
    mix p.w (fun a => f a • D) = p.E f • D := by
  simp only [mix,Draw.E,smul_smul,Finset.sum_smul]

/-- Compute a matrix coefficient of an expectation by scalar averaging. -/
lemma m_ip (u v : ι → ℂ) :
    ip u (mix p.w R *ᵥ v) = p.E (fun a => ip u (R a *ᵥ v)) := by
  rw [apply_mix,Draw.mean_ip]

/-- The square of a Hermitian mean is bounded by the mean square. -/
lemma m_jensen [DecidableEq ι] (h : ∀ a, (R a)ᴴ = R a) :
    (mix p.w R)^2 ≤ mix p.w (fun a => (R a)^2) := by
  have e := gram_mean p.w p.pos p.total R
  change Bridge.gram (mix p.w R) ≤ mix p.w (fun a => Bridge.gram (R a)) at e
  simp only [Bridge.gram,m_herm p R h,h,← pow_two] at e
  exact e

end Channel

end

/-! Dinur/paper/costbatch.tex eq:credit. Express the one-sided
operator M in terms of fine readouts before hashing. -/
set_option maxHeartbeats 220000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Channel
open Wire Hash Leakage

variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

section
variable [DecidableEq ι] (P : Projectors A ι) (N : POVM B ι)

/-- Leakage effect formed from the squares of the pinched readouts. -/
def errorOp := 1 - ∑ c, (HS.pinch P (N.E c))^2

/-- The leakage effect is Hermitian. -/
lemma err_herm : (errorOp P N)ᴴ = errorOp P N := by
  have h (c : B) := (N.posSemidef c).isHermitian.eq
  simp only [errorOp,conjTranspose_sub,conjTranspose_one,conjTranspose_sum,conjTranspose_pow,
    HS.pinch_star,h]

/-- Its quadratic form equals the vector leakage. -/
lemma err_form (u : ι → ℂ) : ip u (errorOp P N *ᵥ u) = leak P N u := by
  have h (c : B) := (HS.pinch_pos P (N.posSemidef c).nonneg).posSemidef.isHermitian.eq
  simp only [errorOp,sub_mulVec,one_mulVec,ip_sub_r,sum_mulVec,ip_sum_r,ip_self,leak]
  congr 1
  exact sum_congr rfl fun c _ => form_sq (R:=HS.pinch P (N.E c)) (h c) u

/-- The leakage effect is positive. -/
lemma err_pos : 0 ≤ errorOp P N :=
  from_forms (err_herm P N) fun u => (leak_nn P N u).trans_eq (err_form P N u).symm

/-- The leakage effect is bounded above by the identity. -/
lemma err_le : errorOp P N ≤ 1 := by
  unfold errorOp
  apply sub_le_self
  refine sum_nonneg fun c _ => ?_
  apply Channel.sq_pos (R:=HS.pinch P (N.E c))
  rw [HS.pinch_star,(N.posSemidef c).isHermitian.eq]

end

variable [DecidableEq ι] [Field F] (S : Scan F ι) (u : ι → ℂ)
  (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Original two-point leakage operator in eq:jointM. -/
def lossOp := mix (Pts).w fun x => mix (Pts).w fun y =>
  mix (S.lines x).w fun w => errorOp (S.P x w) (S.M y)

/-- The original leakage operator represents the averaged vector leakage. -/
lemma lossOp_form : ip u (lossOp S *ᵥ u) = S.amount u := by
  simp only [lossOp,m_ip,err_form,Scan.amount,Scan.original]

/-- Averaging preserves positivity of the original leakage. -/
theorem lossOp_pos : 0 ≤ lossOp S := by
  unfold lossOp
  refine mix_nn (Pts).pos _ fun x => mix_nn (Pts).pos _ fun y => ?_
  exact mix_nn (S.lines x).pos _ fun w => err_pos (S.P x w) (S.M y)

/-- The original leakage operator is at most the identity. -/
theorem lossOp_le : lossOp S ≤ 1 := by
  unfold lossOp
  refine mix_le (Pts).pos (Pts).total _ fun x =>
    mix_le (Pts).pos (Pts).total _ fun y => ?_
  exact mix_le (S.lines x).pos (S.lines x).total _ fun w => err_le (S.P x w) (S.M y)

end Channel

end MIPStar.GapFormal.ScalePrice
