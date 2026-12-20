import Connes.GapFormal.DecodeExcess

/-! costrank.tex, excess paid within the particular class matching the mode. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill


variable (p : Draw B) (φ : B → A) (a : A) {r : ℝ}

/-- Charge the excess mass within one fiber to the full collision excess (sec:directions). -/
lemma class_cost (h : ∀ i, φ i = a → p.w i ≤ r) :
    (p.map φ).w a * ((p.map φ).w a-r) ≤ mass (p.map φ).w-mass p.w := by
  have k (i : B) : (if φ i = a then 1 else 0)*((p.map φ).w a-r) ≤
      (p.map φ).w (φ i)-p.w i := by
    by_cases u : φ i = a
    · rw [if_pos u,one_mul,u]
      exact sub_le_sub_left (h i u) _
    · rw [if_neg u,zero_mul]
      exact sub_nonneg.mpr (atom_le p φ i)
  simpa only [p.scale',atom_mean,p.sub,atom_mass,← map_mass] using p.mono k

/-- Bound the observed atom by its largest contributing weight and root excess (sec:directions). -/
lemma class_bound (hr : 0 ≤ r) (h : ∀ i, φ i = a → p.w i ≤ r) :
    (p.map φ).w a ≤ r+√(mass (p.map φ).w-mass p.w) := by
  rcases le_total ((p.map φ).w a) r with k|k
  · exact k.trans (le_add_of_nonneg_right (sqrt_nonneg _))
  rw [add_comm,← sub_le_iff_le_add]
  apply Real.le_sqrt_of_sq_le
  linarith only [class_cost p φ a h,mul_nonneg (sub_nonneg.mpr k) hr]

omit [Fintype A] in
/-- The average of square roots is bounded by the square root of the average (sec:directions). -/
lemma avg_root (f : B → ℝ) (h : ∀ i, 0 ≤ f i) :
    p.E (fun i => √(f i)) ≤ √(p.E f) := by
  have k := sub_nonneg.mp (variance_pos p (fun i => √(f i)))
  apply Real.le_sqrt_of_sq_le
  simpa only [Real.sq_sqrt (h _)] using k

#print axioms class_bound
#print axioms avg_root
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
