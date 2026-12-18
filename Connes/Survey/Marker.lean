module

public import Connes.Survey.Candidate
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.GyzInterface
public import Connes.Refine.Variance
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.Resolve.Inverse
public import Connes.Refine.Round
public import Connes.Refine.Mass
public import Connes.FineCut.Trial

/-!
# Charge the exceptional space once

Inside P remove the spectral subspace where P M P reaches the marked
level. Every positive test in the remainder has small pairing with M.
The variance increases by at most the trace removed.
-/

@[expose] public section
namespace MIPStar.Connes.Survey

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {M P Y Q : CMatrix d} {U : Fin h → UnitaryMatrix d} {β : ℝ}

theorem supported (hp : IsStarProjection P) (hy : 0 ≤ Y) (hle : Y ≤ P) : Y * P = Y := by
  have hc := (FineCut.contract_square hy (hle.trans hp.le_one)).trans hle
  have hu := star_left_conjugate_le_conjugate hc (1-P)
  have hz : (1-P)*P = 0 := by rw [sub_mul,one_mul,hp.isIdempotentElem.eq,sub_self]
  rw [hp.one_sub.isSelfAdjoint.star_eq,hz,zero_mul] at hu
  have he : star (Y*(1-P)) * (Y*(1-P)) = 0 := by
    apply le_antisymm _ (star_mul_self_nonneg _)
    rw [StarMul.star_mul,hp.one_sub.isSelfAdjoint.star_eq,hy.isSelfAdjoint.star_eq,
      ← mul_assoc,mul_assoc (1-P) Y Y]
    exact hu
  have h := (CStarRing.star_mul_self_eq_zero_iff _).mp he
  rwa [mul_sub,mul_one,sub_eq_zero,eq_comm] at h

theorem variance_cut (c : Channel U β) (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (hle : Q ≤ P) :
    c.variance Q ≤ c.variance P + (normalizedTrace (P-Q)).re := by
  have h := normalizedTrace_mul_re_mono (sub_nonneg.mpr hle) (c.symm_le_one hp.le_one)
  have g := normalizedTrace_mul_re_mono (sub_nonneg.mpr hle) (c.symm_le_one hq.le_one)
  rw [sub_mul,mul_one,normalizedTrace_sub,Complex.sub_re,c.symm_flip Q P] at h
  rw [sub_mul,mul_one,normalizedTrace_sub,Complex.sub_re] at g
  rw [Channel.variance,Channel.variance,hp.isIdempotentElem.eq,hq.isIdempotentElem.eq]
  simp only [normalizedTrace_sub,Complex.sub_re] at h g ⊢
  linarith only [h,g]

end MIPStar.Connes.Survey
