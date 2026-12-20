import Connes.GapFormal.Range
import Connes.GapFormal.Integrated

/-! Dinur/paper/costexpose.tex, eq:expbudget. Extract the actual image
component using a dual variable that need not be invertible. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

omit [DecidableEq ι] [DecidableEq τ] in
/-- Evaluate the linear and quadratic terms at the chosen multiple of the range inverse
(eq:expbudget). -/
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
tariff gives twice the projected Gram alone (eq:expbudget). -/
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
the conditional mean (eq:expbudget). -/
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

#print axioms image_cost
#print axioms bill_average
end MIPStar.GapFormal.Image
