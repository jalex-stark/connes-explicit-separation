import Connes.Phase3Obstruction.LensProduct

/-! Compare the two halves in trace form. The measured error is
paired against the difference of the lift and the original first
half, with a residual square since both original actions are isometric.
-/
namespace MIPStar.Connes.Phase3Obstruction.Lens
open AltPort Crown Weighted FiveSharp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 980000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} {F : Matrix (Fin d) (Fin P.rank) ℂ}
  {x z : UnitaryMatrix d} {y w : UnitaryMatrix P.rank} {α β k j ε r : ℝ}

local notation "tr" => matrixTraceReal 1
local notation "hs" => rectHSNorm 1

namespace Match

omit [NeZero d] in
theorem one (g : Frame P F) : Match P F 1 1 0 0 := by
  refine ⟨g,le_rfl,by rw [disp_one,zero_mul],Lift.one _,?_⟩
  intro T _
  have e : cut F 1 = 1 := by
    change Fᴴ * ((1:CMatrix d) * F) = 1
    rw [Matrix.one_mul,g.iso]
  change |tr (T * (1 - cut F 1))| ≤ _
  simp [e]

theorem pow (a : Match P F x y α k) (i : ℕ) :
    Match P F (x^i) (y^i) (i*α) (i*k) := by
  induction i with
  | zero => rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul,zero_mul]; exact one a.frame
  | succ i ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact ih.mul a

theorem pair (a : Match P F x y α k) (_e : 0 ≤ ε)
    (u : WeightedNear P (ε * hsNorm P) x z) :
    tr (y.valᴴ * (cut F x - cut F z)) ≤ (α*ε + ε^2/2) * P.rank := by
  let R := x.val * F
  let S := z.val * F
  let Y := F * y.val
  have hr : Rᴴ * R = 1 := a.frame.unitary x
  have hs' : Sᴴ * S = 1 := a.frame.unitary z
  have h : hs (R-S) ≤ ε * Real.sqrt P.rank := by
    unfold R S
    rw [← Matrix.sub_mul,← rectHSNorm_mul_frame_adjoint 1 a.frame.iso _, Matrix.mul_assoc,a.frame.range]
    exact raw_corner a.frame.proj u
  have l : hs (Y-R) ≤ α * Real.sqrt P.rank := by rw [rectHSNorm_sub_comm]; exact a.close
  have f := (le_abs_self _).trans ((gram (Y-R) (R-S)).trans
    (mul_le_mul l h (rectHSNorm_nonneg _ _) (mul_nonneg a.pos (Real.sqrt_nonneg _))))
  rw [conjTranspose_sub,Matrix.sub_mul,matrixTraceReal_sub,Matrix.mul_sub Rᴴ,hr,
    matrixTraceReal_sub] at f
  have q := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) h 2
  rw [rectHSNorm_sub_sq,hr,hs',mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at q
  have b : Yᴴ * (R-S) = y.valᴴ * (cut F x - cut F z) := by
    rw [show Y = F*y.val from rfl,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_sub Fᴴ]
    rfl
  rw [b] at f
  linarith only [q,f,congrArg (fun t => α*ε*t) (Real.sq_sqrt (Nat.cast_nonneg P.rank))]

variable [NeZero P.rank]

theorem compare (a : Match P F x y α k) (b : Match P F z w β j)
    (e : 0 ≤ ε) (p : 0 ≤ r) (u : WeightedNear P (ε*hsNorm P) x z)
    (c : (α^2 + β^2 + k + j)/2 + 2*α*ε + ε^2 ≤ r^2) :
    Near r y w := by
  have t : ‖y.valᴴ‖ ≤ 1 := unit y⁻¹
  have ha := (le_abs_self _).trans (a.test _ t)
  have hb := (neg_le_abs _).trans (b.test _ t)
  have m := a.pair e u
  have l : y.valᴴ * y.val = 1 := y.prop.1
  have v : w.valᴴ * w.val = 1 := w.prop.1
  rw [Matrix.mul_sub,l,matrixTraceReal_sub] at ha
  rw [Matrix.mul_sub,matrixTraceReal_sub] at hb m
  have hn : 0 < (P.rank:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  change hsNorm (y.val-w.val) ≤ r
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hn)).mp
  rw [←raw_hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [rectHSNorm_sub_sq,l,v,mul_pow,Real.sq_sqrt hn.le]
  linarith only [ha,hb,m,mul_le_mul_of_nonneg_right c hn.le]

end Match
#print axioms Match.compare
end MIPStar.Connes.Phase3Obstruction.Lens
