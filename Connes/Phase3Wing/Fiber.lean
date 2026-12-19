import Connes.Phase3Wing.CleanPath
import Connes.Phase3Wing.Bisect

/-! Two conditional tests are orthogonal within each active outcome.
The complementary active outcomes agree up to the primary comparison
cost. These facts permit a separate squared-norm estimate on each. -/
namespace MIPStar.Connes.Phase3Wing.Fiber
open Square Matrix AltPort Trit Wire Refine
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 32768
variable {d k : ℕ} {T : Rect d k} {δ η : ℝ}

theorem split_left {P : M d} (h : IsStarProjection P) (T : Rect d k) :
    size T ^ 2 = size (P*T)^2 + size ((1-P)*T)^2 := by
  have a := Balance.pieces h Tᴴ
  simp only [size,rectHSNorm_conjTranspose] at a
  simp only [size]
  rw [← rectHSNorm_conjTranspose _ (P*T),← rectHSNorm_conjTranspose _ ((1-P)*T),
    conjTranspose_mul,conjTranspose_mul,h.isSelfAdjoint.isHermitian.eq,
    h.one_sub.isSelfAdjoint.isHermitian.eq]
  exact a

theorem active_sum (P : Obs d) (T : Rect d k) :
    size (active P*T)^2 = size (face P 0*T)^2 + size (face P 1*T)^2 := by
  rw [split_left (face_proj P 0),← Matrix.mul_assoc,← Matrix.mul_assoc,
    keep_first,reject_first]

theorem squared : ∀ k j a r, split j a ≠ r →
    cost k j a r 0 0 ^ 2 + cost k j a r 0 1 ^ 2 +
      (cost k j a r 1 0 ^ 2 + cost k j a r 1 1 ^ 2) ≤ 7 := by decide

theorem energy {a b c e : ℕ}
    (x : a+b+(c+e) ≤ 5)
    (y : a^2+b^2+(c^2+e^2) ≤ 7) (n : 0 ≤ η) (g : 0 ≤ δ) :
    (a*η+δ)^2+(b*η+δ)^2+((c*η+δ)^2+(e*η+δ)^2) ≤ (8/3*η+2*δ)^2 := by
  have p : (a:ℝ)+b+(c+e) ≤ 5 := by exact_mod_cast x
  have q : (a:ℝ)^2+b^2+(c^2+e^2) ≤ 7 := by exact_mod_cast y
  have h := mul_nonneg n g
  linarith only [mul_le_mul_of_nonneg_right p h,mul_le_mul_of_nonneg_right q (sq_nonneg η),
    h,sq_nonneg η]

theorem assemble {Y : Rect d k} {P Q : Obs d} {a : ℝ} (n : 0 ≤ a) (g : 0 ≤ δ)
    (h : Square.Close (2*δ) ((1-active P)*Y) (active Q*Y))
    (b : size (face P 0*Y)^2 + size (face P 1*Y)^2 +
      (size (face Q 0*Y)^2 + size (face Q 1*Y)^2) ≤ a^2) :
    size Y ≤ a+2*δ := by
  rw [← active_sum,← active_sum] at b
  have e : size (active Q*Y) ≤ a := by
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) n).mp
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans b
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [split_left (active_proj P)]
  have v := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) h.bound 2
  linarith only [v,b,mul_le_mul_of_nonneg_right e g]

#print axioms assemble
end
end MIPStar.Connes.Phase3Wing.Fiber
