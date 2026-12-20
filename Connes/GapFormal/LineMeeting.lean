import Connes.GapFormal.ExamTerms

/-! Dinur/paper/costdirect.tex. Opposite endpoint readouts are a
coarsening of the comparison required on the P test. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

namespace Sampler
variable (a : Sampler d X R)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq) f.price ι κ)

open Real
variable [Fintype L] (P : A → Projectors L ι) (Q : A → Projectors L κ)
variable [Fintype F] [DecidableEq F] (c : Claims d D R)

open Stack
variable (p : a.PointTest c V)

omit [Fintype L] in
/-- Disagreeing line evaluations force rejection of the line comparison (sec:direct). -/
lemma meeting_cost (i : T) (r : R) (x y : X) (hx : (a.through i r).w x ≠ 0)
    (hy : (a.through i r).w y ≠ 0) :
    a.meeting S c p i r x y ≤ rejectAt S (a.pure S i) x y := by
  rw [meeting,read_miss]
  exact restrict_event (S.P x) (S.Q y) _ (good:=V x y)
    (fun b e h => by simp [p.pair i r x y hx hy b e h]) _

omit [Fintype L] in
/-- The conditional pure line budget covers both orders of the meeting test (sec:direct). -/
lemma opposite_price (ha : a.Valid) (i : T) :
    a.data.E (fun r => (a.through i r).E fun x => (a.through i r).E fun y =>
      (a.meeting S c p i r y x+a.meeting S c p i r x y)/2) ≤ (a.loc i).lineBill S := by
  refine le_trans ?_ ((ha.loc i).pure S)
  let v := rejectAt S (a.pure S i)
  change _ ≤ (a.loc i).P.E fun z => v z.1 z.2
  have e := p.law i (fun x y => (v y x+v x y)/2)
  have h := ha.swap (d.addr i) (fun z => v z.1 z.2)
  change (a.loc i).P.E (fun z => v z.2 z.1) = (a.loc i).P.E (fun z => v z.1 z.2) at h
  conv_rhs at e =>
    rw [show (fun z : X × X => (v z.2 z.1+v z.1 z.2)/2) =
      (fun z => (v z.2 z.1+v z.1 z.2)*2⁻¹) from funext fun _ => div_eq_mul_inv ..,
      Draw.scale',Draw.add,h,← div_eq_mul_inv,add_self_div_two]
  rw [← e]
  refine a.data.mono fun r => DrawCost.on_support _ fun x hx =>
    DrawCost.on_support _ fun y hy => div_le_div_of_nonneg_right ?_ (by norm_num)
  exact add_le_add (a.meeting_cost S c p i r y x hy hx) (a.meeting_cost S c p i r x y hx hy)

omit [Fintype L] in
/-- Average the meeting error into the physical two-line payment (sec:direct). -/
theorem second_price (ha : a.Valid) :
    a.exam.E (a.second S c p) ≤
    (1+1/(f.tp-1))*E₂ (fair a.menu.P) (Signal.loss S)+f.TP*E₂ (fair a.menu.P) S.D := by
  rw [← a.pure_fee S ha,a.exam_E,tape,Draw.product_E]
  exact d.sample.mono (a.opposite_price S c p ha)

end Sampler
#print axioms Sampler.meeting_cost
#print axioms Sampler.second_price
end MIPStar.GapFormal.ScalePrice
