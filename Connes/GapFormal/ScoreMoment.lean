import Connes.GapFormal.ScorePlayer

/-! costscore.tex eq:score. From a good label to the trace inequality. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 660000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Score
open Fee Bill BridgeLift

variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))


variable {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)

include p g in
/-- Turn the predicted mass of one label into a resolvent trace bound (eq:score). -/
theorem lower (k : A) {v : ℝ} (l : 1/2 ≤ v) (r : v ≤ 1)
    (hit : v ≤ tr (prediction S f k*X)) :
    gain v ≤ tr (resol S m.good * X) := by
  refine le_trans ?_ (bound_left (resolvent_lower m k l r) p)
  simp only [bar,map_add,map_sub,map_smul,map_one,fc_id,Matrix.add_mul,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.one_mul,tr_add,tr_sub,tr_smul,g,mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (slope_nn l r) (sub_nonneg.mpr hit))

/-- Collision loss plus the directional variance price (eq:score). -/
def debit (S : Scan F ι) (X : Op ι) :=
  1-Flow.collision S X + 433/100*tr (Channel.variance (primary S)*X)

/-- costdirections.tex eq:momentgoal, using the charged loss at this bound. -/
def Moment (S : Scan F ι) (f : A → Point F → F) : Prop :=
  ∀ X : Op ι, 0 ≤ X → tr X = 1 → debit S X ≤ θ →
    ∃ (k : A) (t : ℝ), 0 ≤ t ∧ t < 1/2 ∧
      1-t ≤ tr (prediction S f k*X) ∧ 2*t*(edge-t) ≤ debit S X

/-- Deduce the decoder's sorted score from the moment estimate (eq:score). -/
theorem scored (s : Moment S f) : Flow.Scored m := by
  intro X p g
  change θ ≤ debit S X + _
  have v := mul_pos θ_pos k_pos
  rcases le_total θ (debit S X) with e|e
  · exact e.trans (le_add_of_nonneg_right
      (mul_nonneg v.le (positive_pair (resol_pos S m.good_pos) p)))
  obtain ⟨k,t,a,b,c,d⟩ := s X p g e
  have z := lower m p g k (by linarith only [b] : 1/2 ≤ 1-t) (by linarith only [a]) c
  exact (rate a b.le).trans (add_le_add d (mul_le_mul_of_nonneg_left z v.le))

#print axioms lower
#print axioms scored
end Score
end Grove
end MIPStar.GapFormal.ScalePrice
