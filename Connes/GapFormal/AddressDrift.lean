import Connes.GapFormal.AddressBill

/-! Dinur/paper/costdirect.tex G_m. Restrict the displaced variance
to the pure line marginal before going to the line midpoint. -/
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


/-- Split variation around a fixed center into the two style contributions (sec:direct). -/
lemma blend_center (C : ι × κ → ℂ) :
    d.side.variation d.side S.u S.v C =
      W.u*d.line.variation d.line S.u S.v C+
      (1-W.u)*d.batch.variation d.batch S.u S.v C := by
  simp only [side,Draw.variation,Draw.spread,blend_E]
  ring

/-- The mixed spread pays for the displacement from the line midpoint (sec:direct). -/
lemma line_motion (C : ι × κ → ℂ) :
    W.u*N₂ (d.lineMid S-C) ≤ d.side.variation d.side S.u S.v C := by
  rw [blend_center,change_center S.u S.v d.line d.line C]
  have u := W.mixWeights.2.2.2.1.le
  have v := sub_nonneg.mpr W.mixWeights.2.2.2.2.1.le
  unfold lineMid
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (d.line.variation_nn ..)) u)
    (mul_nonneg v (d.batch.variation_nn ..))

/-- The line correlation and separation prices control pure line spread (sec:direct). -/
theorem Valid.line_spread {d : LocalTests X} (h : d.Valid) :
    d.line.variation d.line S.u S.v (d.lineMid S) ≤
      (628/1000)/(1-W.s₀)*E₂ d.P S.D :=
  local_drift S f.sep h.lines (by norm_num [W.s₀]) (by norm_num [W.s₀])

/-- Convert the mixed variance payment to the squared center displacement (sec:direct). -/
private lemma drift_identity (t : Tariff) (x : ℝ) :
    (1+t.c)*((628/1000)/(1-W.s₁)*x)/W.u =
      W.centerDrift t^2*(W.totalMix*x) := by
  have hu := W.mixWeights.2.2.2.1
  have ht := price_pos
  have hs : 0 < 1-W.s₁ := by norm_num [W.s₁]
  have hc := t.pos.2.1
  rw [W.centerDrift,sq_sqrt (by positivity)]
  field_simp

/-- The mixed price covers motion from the selected center to the line midpoint (sec:direct). -/
theorem Valid.movement {d : LocalTests X} (h : d.Valid)
    (hi : E₂ d.I (Signal.loss S) = 0) {C : ι × κ → ℂ}
    (hm : N₂ (C-d.mid S) ≤ t.c*d.varAt S) :
    N₂ (d.lineMid S-C) ≤ W.centerDrift t^2*(t.T*d.totalBill S) := by
  have hp := W.mixWeights.2.2.2.1
  have ht := t.pos.2.1
  have h₁ := keep_center S.u S.v d.side d.side hm
  have h₂ := local_drift S f.sep h.mixed W.s₁_pos.le (by norm_num [W.s₁])
  have he := (d.line_motion S C).trans (h₁.trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  have hh := (le_div_iff₀' hp).mpr he
  rw [drift_identity] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [bills d S hi,mul_left_comm t.T]
  apply mul_le_mul_of_nonneg_left _ price_pos.le
  have hm' : E₂ d.pairs S.D ≤ billed S d.pairs :=
    le_add_of_nonneg_left (mul_nonneg t.pos.1.le (d.cost_nn S))
  exact hm'.trans (le_mul_of_one_le_left
    ((d.pairs.nn fun z => S.nonneg z.1 z.2).trans hm') f.fee.1)

/-- Joint rejection, movement relative to the actual midpoint, and movement relative to the line
midpoint for the same choice of center (sec:direct). -/
theorem Valid.centers {d : LocalTests X} (h : d.Valid)
    (hi : E₂ d.I (Signal.loss S) = 0) :
    ∃ C, d.jointCost S C ≤ t.T*d.totalBill S ∧
      N₂ (d.mid S-C) ≤ t.c*d.varAt S ∧
      N₂ (d.lineMid S-C) ≤ W.centerDrift t^2*(t.T*d.totalBill S) := by
  obtain ⟨C,he,hm⟩ := f.mixture.apply S h.mixed
  exact ⟨C,d.actual_cost S hi he,(Stack.flip_sub ..).trans_le hm,h.movement S hi hm⟩

end LocalTests
#print axioms LocalTests.Valid.line_spread
#print axioms LocalTests.Valid.movement
#print axioms LocalTests.Valid.centers
end MIPStar.GapFormal.ScalePrice
