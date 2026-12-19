import Connes.Phase3Wing.LanternRate

/-! The two selector errors are components of one discrepancy.
The preparation unitary places them on orthogonal right supports. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix AltPort Finset Phase3Small
open Win (sign colsign)
open Wide (lo hi jump backjump ne band band_sum)
open Phase3Small.Flow (base cut)
open Phase3Small.Shift (cell)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    {r : Gauge g A B C} (ok : Fine r)

theorem orth_right (W : M k) (w : IsStarProjection W) (X Y : Rect d k)
    (a : ℂ) (h : ‖a‖ = 1) :
    size (Complex.I • (X*W-X) - a • (Y*W))^2 =
      size (X*W-X)^2 + size (Y*W)^2 := by
  have id : W*W = W := w.isIdempotentElem
  have adj : Wᴴ = W := w.isSelfAdjoint
  let V := Complex.I • (X*W-X)
  let U := a • (Y*W)
  have z : V*Uᴴ = 0 := by
    simp only [V,U,conjTranspose_smul,conjTranspose_mul,adj,Matrix.smul_mul,Matrix.mul_smul]
    rw [← Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_assoc X W W,id,sub_self,Matrix.zero_mul]
    simp
  have eq : size (V-U)^2 = size V^2+size U^2 := by
    have e : size (Vᴴ-Uᴴ)^2 = size (Vᴴ)^2+size (Uᴴ)^2 := by
      rw [size,rectHSNorm_sub_sq,matrixTraceReal_gram,matrixTraceReal_gram,conjTranspose_conjTranspose,z]
      simp [size,matrixTraceReal]
    have l (A : Rect d k) : size Aᴴ = size A := rectHSNorm_conjTranspose _ _
    rwa [← conjTranspose_sub,l,l,l] at e
  rw [eq]
  simp only [V,U,size,rectHSNorm_smul,Complex.norm_I,h,one_mul]

include ok
theorem disjoint (i j : I) (h : i ≠ j) :
    size (g.atC i*g.W i j-g.atC i)^2 + size (g.atC j*g.W i j)^2 ≤ tip r (sep i j)^2 := by
  let E := (g.p 0).pick (chosen i j) * T - T * g.W i j
  have d : size E ≤ tip r (sep i j) := ok _ (ch i (sep i j))
  have e := (Spill.pair ((g.p 0).Eproj i) ((g.p 0).Eproj j)
    (Obs.Eorth _ h.symm) E).trans (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) d 2)
  have pick (x : I) : (g.p 0).E x*E =
      bit (chosen i j (Win.gray x)) • (g.atC x) - g.atC x*g.W i j := by
    rw [show (g.p 0).E x*E = _ from Matrix.mul_sub _ _ _,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,Obs.E,Obs.pick,Obs.at_left,Matrix.smul_mul]
    rfl
  rw [pick,pick,chosen_yes,chosen_no i j h] at e
  rw [← size_neg (g.atC i*g.W i j-g.atC i),neg_sub]
  simpa only [bit,if_true,Bool.false_eq_true,if_false,zero_smul,one_smul,zero_sub,size_neg] using e

theorem pair_band (j : J) (b : I) :
    Square.Close (tip r j) (g.atC (lo j b) + g.atC (hi j b)) (T * band (g.q j) b) := by
  have h := ok j (sign b 0)
  have a : (fun a => decide (sign a j = sign b 0)) = together (lo j b) (hi j b) :=
    funext ((by decide : ∀ j b a, decide (sign a j = sign b 0) = together (lo j b) (hi j b) a) j b)
  have t : (fun a => decide (colsign a j 0 = sign b 0)) = (fun a => decide (sign a 0 = sign b 0)) :=
    funext ((by decide : ∀ j b a, decide (colsign a j 0 = sign b 0) = decide (sign a 0 = sign b 0)) j b)
  rw [a,t,Obs.split_pair _ (ne j b),Matrix.add_mul] at h
  exact h

theorem on_band (j : J) (b : I) :
    Square.Close (tip r j) (g.atC (lo j b)) (g.atC (lo j b) * band (g.q j) b) := by
  have t := (pair_band ok j b).lproj ((g.p 0).Eproj (lo j b))
  unfold Snap.atC at *
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,((g.p 0).Eproj _).isIdempotentElem.eq,
    Obs.Eorth _ (ne j b),Matrix.zero_mul,add_zero] at t
  exact t

theorem main_term (j : J) (b : I) :
    Square.Close (2*tip r j) ((2:ℂ) • (base g j b * cell g j b))
      (base g j b + pm (sign b 1) • (base g j b * ((g.q j).row 1).val)) := by
  rw [← Matrix.mul_smul,cell,band_sum,Matrix.mul_add,Matrix.mul_smul,
    ← Matrix.mul_assoc]
  have p := (on_band ok j b).symm
  exact (p.add ((p.right _).pm _)).mono (by linarith)

#print axioms disjoint
#print axioms main_term
end
end MIPStar.Connes.Phase3Wing.Lantern
