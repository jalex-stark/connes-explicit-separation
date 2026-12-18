module

public import Connes.BroadClip.Support
public import Connes.BroadClip.Leak

@[expose] public section
/-! The variance of a positive compression is controlled by the same
quadratic leakage that is propagated through the broad cuts. -/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d : ℕ} {X T R : CMatrix d}

theorem mass (ht : 0 ≤ T) (hu : T ≤ 1) (hx : 0 ≤ X) :
    (normalizedTrace (T*X*T)).re ≤ (normalizedTrace X).re := by
  have h := normalizedTrace_mul_re_mono hx ((FineCut.contract_square ht hu).trans hu)
  rw [mul_one,normalizedTrace_mul_comm X] at h
  rwa [normalizedTrace_mul_comm _ T,← mul_assoc]

theorem loss (ht : 0 ≤ T) (hu : T ≤ 1) (hx : 0 ≤ X) (hv : X ≤ 1)
    (hr : 1-T*T ≤ R*R) :
    (normalizedTrace (X*X)).re ≤ (normalizedTrace ((T*X*T)*(T*X*T))).re + 2*leak R X := by
  let A := T*T
  have ha : A ≤ 1 := (FineCut.contract_square ht hu).trans hu
  have hc := star_left_conjugate_le_conjugate ha X
  rw [hx.isSelfAdjoint.star_eq,mul_one] at hc
  have hxx := FineCut.contract_square hx hv
  have hh := normalizedTrace_mul_re_mono (sub_nonneg.mpr ha) hxx
  have h' := normalizedTrace_mul_re_mono (sub_nonneg.mpr ha) (hc.trans hxx)
  have hv' := normalizedTrace_mul_re_mono hx hr
  rw [normalizedTrace_mul_comm X,normalizedTrace_mul_comm X] at hv'
  have he : normalizedTrace ((T*X*T)*(T*X*T)) = normalizedTrace (A*(X*A*X)) := by
    rw [←mul_assoc,←mul_assoc,normalizedTrace_mul_comm _ T]
    simp only [A,mul_assoc]
  rw [he,leak]
  change (normalizedTrace ((1-A)*X)).re ≤ _ at hv'
  have hz : normalizedTrace (X*A*X) = normalizedTrace (A*(X*X)) := by
    rw [mul_assoc X A,normalizedTrace_mul_comm X,mul_assoc]
  rw [sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re] at hh
  rw [sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re,hz] at h'
  linarith only [hh,h',hv']

theorem window_leak (ht : 0 ≤ T) (hu : T ≤ 1) (hx : 0 ≤ X) (hv : X ≤ 1)
    (hr : 1-T*T ≤ R*R) :
    Pulse.variance (T*X*T) ≤ Pulse.variance X + 2*leak R X := by
  simp only [Pulse.variance,normalizedTrace_sub,Complex.sub_re]
  linarith only [mass ht hu hx,loss ht hu hx hv hr]

end
end MIPStar.Connes.BroadClip
