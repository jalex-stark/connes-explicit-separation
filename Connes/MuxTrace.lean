import Connes.MatrixSupport.Trace
import Connes.MuxMeasure

/-! MUX §5. Squared amplitudes add under arbitrary coarsening.
This is used for synchronization and for the mass of the origin pair. -/
namespace MIPStar.Connes.Mux
open MIPStar.Connes.MatrixSupport
open Square AltPort Matrix Finset
noncomputable section

variable {d k : ℕ} {α β γ δ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ]
    (p : Meter α d) (q : Meter β k) (T : Rect d k)

theorem squared (a : α) (b : β) :
    size (p.P a*T*q.P b)^2 = (Tᴴ*p.P a*T*q.P b).trace.re := by
  rw [size,rectHSNorm_sq,Nat.cast_one,div_one,← Complex.ofReal_re
    (∑ i, ∑ j, ‖(p.P a*T*q.P b) i j‖^2),← rectangular_trace_gram]
  rw [conjTranspose_mul,conjTranspose_mul,p.ok.adj,q.ok.adj]
  have e : (q.P b*(Tᴴ*p.P a))*(p.P a*T*q.P b) = q.P b*(Tᴴ*p.P a*T*q.P b) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (p.P a) (p.P a),p.ok.idem]
  rw [e,trace_mul_comm (q.P b),Matrix.mul_assoc]
  rw [q.ok.idem]

theorem mass :
    ∑ a, ∑ b, size (p.P a*T*q.P b)^2 = size T^2 := by
  simp only [squared,← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,q.ok.total,
    Matrix.mul_one,← Matrix.sum_mul,← Matrix.mul_sum,p.ok.total,rectangular_trace_gram,
    Complex.ofReal_re]
  rw [size,rectHSNorm_sq,Nat.cast_one,div_one]

theorem coarse_sq (f : α → γ) (g : β → δ) (u : γ) (v : δ) :
    size ((p.post f).P u*T*(q.post g).P v)^2 =
      ∑ a, ∑ b, if f a = u ∧ g b = v then size (p.P a*T*q.P b)^2 else 0 := by
  rw [squared]
  simp only [squared,Meter.post,Meter.bunch]
  have h : Tᴴ * (∑ a, if f a = u then p.P a else 0) =
      ∑ a, Tᴴ * (if f a = u then p.P a else 0) := by rw [Matrix.mul_sum]
  rw [h,Matrix.sum_mul,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : f a = u <;> by_cases e : g b = v <;> simp [h,e]

#print axioms mass
#print axioms coarse_sq
end
end MIPStar.Connes.Mux
