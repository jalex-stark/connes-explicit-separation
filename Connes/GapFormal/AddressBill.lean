import Connes.GapFormal.BlendCorr
import Connes.GapFormal.LocalDrift

/-! Dinur/paper/costmoving.tex eq:mixroot. Allocate the actual rejection
loss on P and J and only the entropy cost on the pilot. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open Real
namespace LocalTests
variable {X : Type} [Fintype X] (d : LocalTests X)

variable {A ι κ : Type} [Nonempty X] [Fintype A] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {G : Game X X A A} {t : Tariff} {f : Fees t}
  (S : Exposure G f.price ι κ)


/-- Combine scaled rejection and entropy costs for a pair draw (eq:mixroot). -/
def billed (p : Draw (X × X)) := t.k*E₂ p (Signal.loss S)+E₂ p S.D

/-- Weighted cost of the two active tests and the pilot's entropy (eq:mixroot). -/
def totalBill := W.wp*billed S d.P + W.wj*billed S (fair d.J)+W.wi*E₂ d.I S.D
/-- Pure line cost with the fixed midpoint rate (eq:mixroot). -/
def lineBill := (1+1/(f.tp-1))*E₂ d.P (Signal.loss S)+f.TP*E₂ d.P S.D

/-- Rejection on the pure line draw at a fixed center (eq:mixroot). -/
def pointCost (C : ι × κ → ℂ) := E₂ d.P (rejectAt S C)
/-- Joint rejection price for the active line and batch comparisons (eq:mixroot). -/
def jointCost (C : ι × κ → ℂ) :=
  W.wp*d.pointCost S C+W.wj*E₂ (fair d.J) (rejectAt S C)

/-- Midpoint computed on the line marginal alone (eq:mixroot). -/
def lineMid := d.line.center d.line S.u S.v
/-- Midpoint for the complete mixed marginal (eq:mixroot). -/
def mid := d.side.center d.side S.u S.v
/-- Variation of the mixed family about its midpoint (eq:mixroot). -/
def varAt := d.side.variation d.side S.u S.v (d.mid S)

/-- The combined mixture price is positive (eq:mixroot). -/
lemma price_pos : 0 < W.totalMix := by
  obtain ⟨hp,hj,hi,_⟩ := W.mixWeights
  unfold W.totalMix
  positivity

/-- The rejection mass under the mixed law is nonnegative (eq:mixroot). -/
lemma cost_nn : 0 ≤ E₂ d.pairs (Signal.loss S) := d.pairs.nn fun _ => event_nn _ _ _ _

/-- When the pilot loss vanishes, the weighted cost equals the scaled mixture cost (eq:mixroot). -/
lemma bills (hi : E₂ d.I (Signal.loss S) = 0) :
    d.totalBill S = W.totalMix*billed S d.pairs := by
  unfold totalBill billed E₂
  rw [mul_add W.totalMix,mul_left_comm W.totalMix t.k,d.priced,d.priced]
  unfold E₂ at hi
  rw [hi]
  ring

/-- Adding the pilot gives an upper bound on rejection at the common center (eq:mixroot). -/
lemma joint_le (C : ι × κ → ℂ) :
    d.jointCost S C ≤ W.totalMix*E₂ d.pairs (rejectAt S C) := by
  simp only [jointCost,pointCost,E₂,d.priced]
  exact le_add_of_nonneg_right (mul_nonneg W.mixWeights.2.2.1.le
    (d.I.nn fun _ => event_nn _ _ _ _))

/-- Transfer the mixed motion bound back to the two physical tests (eq:mixroot). -/
theorem actual_cost (hi : E₂ d.I (Signal.loss S) = 0) {C : ι × κ → ℂ}
    (he : E₂ d.pairs (rejectAt S C) ≤
      (1+1/(f.td-1))*E₂ d.pairs (Signal.loss S)+t.T*E₂ d.pairs S.D) :
    d.jointCost S C ≤ t.T*d.totalBill S := by
  rw [bills d S hi,mul_left_comm]
  refine (d.joint_le S C).trans (mul_le_mul_of_nonneg_left (he.trans ?_) price_pos.le)
  rw [billed,mul_add,← mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_right f.loss (d.cost_nn S)) _

/-- Apply the pure line estimate at its own midpoint (eq:mixroot). -/
theorem Valid.pure {d : LocalTests X} (h : d.Valid) :
    d.pointCost S (d.lineMid S) ≤ d.lineBill S := f.lines.fixed S h.lines

end LocalTests
#print axioms LocalTests.bills
#print axioms LocalTests.actual_cost
#print axioms LocalTests.Valid.pure
end MIPStar.GapFormal.ScalePrice
