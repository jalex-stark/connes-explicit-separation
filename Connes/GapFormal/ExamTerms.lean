import Connes.GapFormal.PointTest

/-! Dinur/paper/costdirect.tex, the five terms of the endpoint estimate
evaluated on a common sample. No compatibility of the two lines is
required for the pointwise triangle inequality. -/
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

/-- Final claim error in the selected orientation (sec:direct). -/
def terminal (z : Exam T R X) :=
  if z.2.2.2.2 then (a.trackR S P c z.1 z.2.1).bad (Fin.last 18)
  else (a.trackL S Q c z.1 z.2.1).bad (Fin.last 18)

/-- Disagreement between a successful left decoder and the right line readout (sec:direct). -/
def extraL (i : T) (r : R) (y : X) (u : ι × κ → ℂ) :=
  N₂ (Stack.mismatch (P (d.addr i)) (S.Q y).toProjectors (d.ok (d.addr i))
    (fun _ => true) (c.truth i r (Fin.last 18)) (p.value i r) *ᵥ u)

/-- Disagreement between the left line readout and a successful right decoder (sec:direct). -/
def extraR (i : T) (r : R) (y : X) (u : ι × κ → ℂ) :=
  N₂ (Stack.mismatch (S.P y).toProjectors (Q (d.addr i)) (fun _ => true)
    (d.ok (d.addr i)) (p.value i r) (c.truth i r (Fin.last 18)) *ᵥ u)

/-- Decoder comparison with the additional line at the pure midpoint (sec:direct). -/
def auxiliary (z : Exam T R X) :=
  if z.2.2.2.2 then a.extraL S P c p z.1 z.2.1 z.2.2.2.1 (a.pure S z.1)
  else a.extraR S Q c p z.1 z.2.1 z.2.2.2.1 (a.pure S z.1)

/-- Mismatch of the two line evaluations at their common point (sec:direct). -/
def meeting (i : T) (r : R) (x y : X) :=
  N₂ (Stack.miss (readL (S.P x) (p.value i r)) (readR (S.Q y) (p.value i r)) *ᵥ a.pure S i)

/-- Line mismatch with the sampled physical ordering (sec:direct). -/
def second (z : Exam T R X) :=
  if z.2.2.2.2 then a.meeting S c p z.1 z.2.1 z.2.2.1 z.2.2.2.1
  else a.meeting S c p z.1 z.2.1 z.2.2.2.1 z.2.2.1

/-- Change from the pure midpoint to the selected line vector (sec:direct). -/
def displacement (z : Exam T R X) :=
  if z.2.2.2.2 then N₂ (a.pure S z.1-S.u z.2.2.1)
  else N₂ (a.pure S z.1-S.v z.2.2.1)

/-- Half the dual distance between line evaluation and the final claim (sec:direct). -/
def fourth (z : Exam T R X) :=
  if z.2.2.2.2 then Stack.dual S z.2.2.1 (a.full z.1 z.2.1)
    (p.value z.1 z.2.1) (c.tell z.1 z.2.1 (Fin.last 18))/2
  else Stack.dual S (a.full z.1 z.2.1) z.2.2.1
    (c.tell z.1 z.2.1 (Fin.last 18)) (p.value z.1 z.2.1)/2

/-- Squared distance between the two exposed prompt vectors (sec:direct). -/
def fifth (z : Exam T R X) :=
  if z.2.2.2.2 then N₂ (S.u z.2.2.1-S.v (a.full z.1 z.2.1))
  else N₂ (S.u (a.full z.1 z.2.1)-S.v z.2.2.1)

omit [Fintype F] in
/-- The selected final error mass is nonnegative (sec:direct). -/
lemma terminal_nn (z) : 0 ≤ a.terminal S P Q c z := by
  unfold terminal
  split <;> exact PathMass.bad_nn ..

/-- All five terms in the endpoint estimate are nonnegative (sec:direct). -/
lemma terms_nn (z) :
    0 ≤ a.auxiliary S P Q c p z ∧ 0 ≤ a.second S c p z ∧
    0 ≤ a.displacement S z ∧ 0 ≤ a.fourth S c p z ∧ 0 ≤ a.fifth S z := by
  simp only [auxiliary,second,displacement,fourth,fifth]
  split <;> refine ⟨sq_nonnegative _,sq_nonnegative _,sq_nonnegative _,
    div_nonneg (dist_nn ..) (by norm_num),sq_nonnegative _⟩

omit [Fintype F] in
/-- The averaged final error equals the last entry of the measured path (sec:direct). -/
theorem terminal_eq :
    a.exam.E (a.terminal S P Q c) = (a.paths S P Q c).finalMass := by
  unfold terminal PathMass.finalMass
  simp only [exam_E,Bool.false_eq_true,if_false,if_true,Draw.const,path_bad,
    div_eq_mul_inv,Draw.scale',Draw.add]

end Sampler
#print axioms Sampler.terms_nn
#print axioms Sampler.terminal_eq
end MIPStar.GapFormal.ScalePrice
