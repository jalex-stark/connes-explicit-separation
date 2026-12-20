import Connes.GapFormal.FormOrder

/-! Real matrix expectations in Dinur/paper/costweighted.tex.
The law is always the same Draw used for scalar expectations. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable (p : Draw A) (R S : A → Op ι)

omit [Fintype ι] in
/-- Matrix expectation distributes over addition (sec:weighted). -/
lemma m_add : mix p.w (fun a => R a + S a) = mix p.w R + mix p.w S := by
  simp only [mix,smul_add,sum_add_distrib]

omit [Fintype ι] in
/-- Matrix expectation distributes over subtraction (sec:weighted). -/
lemma m_sub : mix p.w (fun a => R a - S a) = mix p.w R - mix p.w S := by
  simp only [mix,smul_sub,sum_sub_distrib]

omit [Fintype ι] in
/-- A common real factor passes through the expectation (sec:weighted). -/
lemma m_scale (r : ℝ) : mix p.w (fun a => r • R a) = r • mix p.w R := by
  simp only [mix,Finset.smul_sum,smul_comm r]

omit [Fintype ι] in
/-- The expectation of a constant matrix is that matrix (sec:weighted). -/
lemma m_const (D : Op ι) : mix p.w (fun _ => D) = D := by
  rw [mix,← Finset.sum_smul,p.total,one_smul]

omit [Fintype ι] in
/-- A mean of Hermitian matrices is Hermitian (sec:weighted). -/
lemma m_herm (h : ∀ a, (R a)ᴴ = R a) : (mix p.w R)ᴴ = mix p.w R := by
  simp only [mix,conjTranspose_sum,conjTranspose_smul,star_trivial,h]

/-- Pull a common left factor out of the matrix mean (sec:weighted). -/
lemma m_left (D : Op ι) : mix p.w (fun a => D*R a) = D*mix p.w R := by
  simp only [mix,Matrix.mul_sum,Matrix.mul_smul]

/-- Pull a common right factor out of the matrix mean (sec:weighted). -/
lemma m_right (D : Op ι) : mix p.w (fun a => R a*D) = mix p.w R*D := by
  simp only [mix,Matrix.sum_mul,Matrix.smul_mul]

/-- Expectation preserves pointwise operator order (sec:weighted). -/
lemma m_mono {R S : A → Op ι} (h : ∀ a, R a ≤ S a) : mix p.w R ≤ mix p.w S :=
  sum_le_sum fun x _ => smul_le_smul_of_nonneg_left (h x) (p.pos x)

omit [Fintype ι] in
/-- Pointwise equality gives equality of the matrix means (sec:weighted). -/
lemma m_cong {R S : A → Op ι} (h : ∀ a, R a = S a) : mix p.w R = mix p.w S :=
  congrArg _ (funext h)

omit [Fintype ι] in
/-- Exchange the two finite matrix expectations (sec:weighted). -/
lemma m_flip (q : Draw B) (T : A → B → Op ι) :
    mix p.w (fun a => mix q.w (T a)) = mix q.w (fun b => mix p.w (fun a => T a b)) := by
  simp only [mix,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [mul_comm]

omit [Fintype ι] in
/-- Commute matrix expectation with a finite sum (sec:weighted). -/
lemma m_sum (T : A → B → Op ι) :
    mix p.w (fun a => ∑ b, T a b) = ∑ b, mix p.w (fun a => T a b) :=
  (mix_sum _ _).symm

omit [Fintype ι] in
/-- Average a scalar multiple of a fixed operator (sec:weighted). -/
lemma m_point (f : A → ℝ) (D : Op ι) :
    mix p.w (fun a => f a • D) = p.E f • D := by
  simp only [mix,Draw.E,smul_smul,Finset.sum_smul]

/-- Compute a matrix coefficient of an expectation by scalar averaging (sec:weighted). -/
lemma m_ip (u v : ι → ℂ) :
    ip u (mix p.w R *ᵥ v) = p.E (fun a => ip u (R a *ᵥ v)) := by
  rw [apply_mix,Draw.mean_ip]

/-- The square of a Hermitian mean is bounded by the mean square (sec:weighted). -/
lemma m_jensen [DecidableEq ι] (h : ∀ a, (R a)ᴴ = R a) :
    (mix p.w R)^2 ≤ mix p.w (fun a => (R a)^2) := by
  have e := gram_mean p.w p.pos p.total R
  change Bridge.gram (mix p.w R) ≤ mix p.w (fun a => Bridge.gram (R a)) at e
  simp only [Bridge.gram,m_herm p R h,h,← pow_two] at e
  exact e

#print axioms m_herm
#print axioms m_jensen
end Channel
end MIPStar.GapFormal.ScalePrice
