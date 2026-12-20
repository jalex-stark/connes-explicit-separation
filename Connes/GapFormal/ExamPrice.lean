import Connes.GapFormal.ExamTerms

/-! Dinur/paper/costdirect.tex, the last three endpoint terms.
Charge the actual line, its comparison and half the displacement. -/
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

omit [Fintype L] [Fintype F] [DecidableEq F] in
/-- Pay for the line vector shift by the two-line separation bound (sec:direct). -/
theorem shift_price (ha : a.Valid) :
    a.exam.E (a.displacement S) ≤ (628/1000)/(1-W.s₀)*E₂ (fair a.menu.P) S.D := by
  refine le_trans (le_of_eq ?_) (a.pure_variance S ha)
  unfold displacement
  rw [a.by_line (fun i _ x => N₂ (a.pure S i-S.v x))
    (fun i _ x => N₂ (a.pure S i-S.u x)),tape,Draw.product_E]
  refine d.sample.cong fun i => ?_
  rw [ha.throughLaw i (fun x => (N₂ (a.pure S i-S.v x)+N₂ (a.pure S i-S.u x))/2)]
  simp only [Draw.variation,Draw.spread,flip_sub (a.pure S i),div_eq_mul_inv,
    Draw.add,Draw.scale']
  rw [add_comm]

omit [Fintype L] in
/-- Use the A comparison and its image price to pay the dual term (sec:direct). -/
theorem fourth_price :
    a.exam.E (a.fourth S c p) ≤
      f.g*f.TA*E₂ (fair a.menu.A) (Signal.loss S)+
      max (628/1000) (f.TA/2)*E₂ (fair a.menu.A) S.D := by
  let v := fun x y => f.g*f.TA*Signal.loss S x y+max (628/1000) (f.TA/2)*S.D x y
  have ev : E₂ (fair a.menu.A) v =
      f.g*f.TA*E₂ (fair a.menu.A) (Signal.loss S)+
      max (628/1000) (f.TA/2)*E₂ (fair a.menu.A) S.D := by
    simp only [E₂,v,Draw.scale,Draw.add]
  rw [← ev,← a.by_both v]
  unfold fourth
  rw [a.by_line
    (fun i r x => Stack.dual S (a.full i r) x (c.tell i r (Fin.last 18)) (p.value i r)/2)
    (fun i r x => Stack.dual S x (a.full i r) (p.value i r) (c.tell i r (Fin.last 18))/2),
    a.by_line (fun i r x => v (a.full i r) x) (fun i r x => v x (a.full i r))]
  refine a.tape.mono fun z => DrawCost.on_support _ fun x hx =>
    div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
  · exact Stack.separate S _ _ _ _ (p.reverse z.1 z.2 x hx) f.last f.last_cost f.sep
  · exact Stack.separate S _ _ _ _ (p.check z.1 z.2 x hx) f.last f.last_cost f.sep

omit [Fintype L] [Fintype F] [DecidableEq F] in
/-- The separation estimate controls the remaining change of vectors on A (sec:direct). -/
theorem fifth_price :
    a.exam.E (a.fifth S) ≤ 1256/1000*E₂ (fair a.menu.A) S.D := by
  unfold fifth
  rw [a.by_both (fun x y => N₂ (S.u x-S.v y)),E₂,E₂,← Draw.scale]
  exact Draw.mono _ fun z => S.separation f.sep z.1 z.2

end Sampler
#print axioms Sampler.shift_price
#print axioms Sampler.fourth_price
#print axioms Sampler.fifth_price
end MIPStar.GapFormal.ScalePrice
