import Connes.Phase3Wing.GlazeCheck
import Connes.Phase3Gap.Parity

/-! Group every failed outcome under a binary label. A replacement of the
left bit moves the grouped operator by at most the one-bit error. -/
namespace MIPStar.Connes.Phase3Wing.Glaze
open Square Matrix Finset Weft AltPort Phase3Small
open Mux (coarse_sq Meter)
open Drift (ban)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {θ : ℝ}

theorem signed (B : Meter I k) (g : Bits) :
    ((B.obs id).spin g).val = 1 - (2:ℂ) • (B.post g).P true := by
  rw [Snap.signed,pick_obs,Nine.twice]
  rfl

theorem right_sub (B : Meter I k) (g h : Bits) (X : Rect d k) :
    size (X * ((B.post g).P true - (B.post h).P true)) ≤ size X := by
  have a := size_sub_le (X * ((B.obs id).spin h).val) (X * ((B.obs id).spin g).val)
  have z : X * ((B.obs id).spin h).val - X * ((B.obs id).spin g).val =
      (2:ℂ) • (X * ((B.post g).P true - (B.post h).P true)) := by
    rw [signed,signed,Matrix.mul_sub,Matrix.mul_sub,sub_sub_sub_cancel_left,
      Matrix.mul_smul,Matrix.mul_smul,← smul_sub,Matrix.mul_sub]
  rw [z,size,rectHSNorm_smul,Complex.norm_ofNat,size,rectHSNorm_mul_unitary,
    size,rectHSNorm_mul_unitary] at a
  unfold size
  linarith only [a]

theorem change_bit (p p' : Meter Bool d) (B : Meter I k) (g h : Bits)
    (a : Square.Close θ (p.P true*T) (p'.P true*T)) :
    Square.Close θ (band p (B.post g) (B.post h) T)
      (band p' (B.post g) (B.post h) T) := by
  have z : band p (B.post g) (B.post h) T - band p' (B.post g) (B.post h) T =
      (p.P true*T - p'.P true*T) * ((B.post g).P true - (B.post h).P true) := by
    have c (q : Meter Bool d) : q.P false = 1 - q.P true := Phase3Gap.complement q true
    simp only [band,c,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub]
    abel
  rw [Square.Close,z]
  exact (right_sub _ _ _ _).trans a

theorem grouped (A : Meter I d) (B : Meter I k) (T : Rect d k)
    (V : I → I → Bool) (f : Bits) :
    (∑ a, ∑ b, if V a b then 0 else size (A.P a*T*B.P b)^2) ≤
      size (band (A.post f) (B.post (ban V f true)) (B.post (ban V f false)) T)^2 := by
  rw [band_sq,coarse_sq,coarse_sq,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  by_cases e : V a b = true
  · rw [if_pos e]
    exact add_nonneg (ite_nonneg (sq_nonneg _) le_rfl) (ite_nonneg (sq_nonneg _) le_rfl)
  · have j : ban V f (f a) b = true := decide_eq_true ⟨a,rfl,Bool.eq_false_iff.mpr e⟩
    cases he : f a <;> simp only [he] at j <;> simp [e,j]

#print axioms grouped
#print axioms change_bit
end
end MIPStar.Connes.Phase3Wing.Glaze
