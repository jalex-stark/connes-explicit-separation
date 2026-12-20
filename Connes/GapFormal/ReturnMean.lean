import Connes.GapFormal.ReadCoarse

/-! Dinur/paper/costpacked.tex. Keep the hidden incoming projector
fixed when averaging the measurement change. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Real

variable {Z : Type} [Fintype Z]

/-- The mean of square roots is bounded by the square root of the mean (sec:packed). -/
lemma mean_root (μ : Draw Z) (v : Z → ℝ) (h : ∀ z, 0 ≤ v z) :
    μ.E (fun z => √(v z)) ≤ √(μ.E v) := by
  have e := μ.cs h (fun _ => zero_le_one) (h:=fun z => √(v z))
    (fun _ => by rw [sqrt_one,mul_one])
  rwa [μ.const,sqrt_one,mul_one] at e

/-- Average a pointwise three-root upper bound on a constant (sec:packed). -/
lemma constant_root (μ : Draw Z) (u v w : Z → ℝ) (c : ℝ)
    (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) (hw : ∀ z, 0 ≤ w z)
    (h : ∀ z, c ≤ √(u z)+√(v z)+√(w z)) :
    c ≤ √(μ.E u)+√(μ.E v)+√(μ.E w) := by
  have e := μ.mono h
  rw [μ.const,μ.add,μ.add] at e
  exact e.trans (add_le_add (add_le_add (mean_root μ u hu) (mean_root μ v hv))
    (mean_root μ w hw))

variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
  [DecidableEq ι] [DecidableEq κ] {μ : Draw Z} {f : Z → P → A} {δ : ℝ}
  (C : Projectors P ι) (Y : Matrix κ ι ℂ) (D : Z → Projectors A κ)

/-- Mean mass on mismatched answers (sec:packed). -/
def lost (μ : Draw Z) (f : Z → P → A) :=
  μ.E fun z => wrong (D z) (coarse C (f z)) Y

/-- Incoming weighted sum before any change of state (sec:packed). -/
def prior (μ : Draw Z) (U : Z → A → Op ι) :=
  μ.E fun z => ∑ a, sqF ((D z).E a*Y*U z a)

omit [DecidableEq P] in
/-- The expected mismatch loss is nonnegative (sec:packed). -/
theorem lost_nn : 0 ≤ lost C Y D μ f :=
  μ.nn fun _ => wrong_nn _ _ _

/-- Control the fixed incoming readout by prior error, mismatch and the surviving off-diagonal
cost (sec:packed). -/
theorem Collision.return_mean {T : P → Op ι} {U : Z → A → Op ι}
    (hc : Collision μ f δ) (hd : 0 ≤ δ)
    (hu : ∀ z a, Orth (U z a)) (he : ∀ z i, U z (f z i) = T i) :
    √(∑ i, sqF (C.E i*(polar Y).X*C.E i*T i)) ≤
      √(prior Y D μ U)+√(2*lost C Y D μ f)+√(δ*sqF (off C (polar Y).X)) := by
  let p := polar Y
  have h := hc.omitted C (off C p.X) hd
  rw [off_id] at h
  unfold prior lost
  rw [← μ.scale]
  refine le_trans ?_ (add_le_add_right (sqrt_le_sqrt h) _)
  apply constant_root μ _ _ _ _ (fun z => sum_nonneg fun a _ => sqF_nn _)
    (fun z => mul_nonneg (by norm_num) (wrong_nn _ _ _))
    (fun z => sum_nonneg fun a _ => sqF_nn _)
  intro z
  simpa only [he] using p.return_cost C (f z) (U z) (hu z) (D z)

#print axioms constant_root
#print axioms Collision.return_mean
end MIPStar.GapFormal.HS
