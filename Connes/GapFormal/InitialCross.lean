import Connes.GapFormal.Tracks
import Connes.GapFormal.SamplerDetection

/-! Dinur/paper/costdirect.tex, the two transfers to the initial
sum comparison B, on the actual full marginals. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 450000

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

/-- Acceptance of the cross test requires equality of the initial claims (sec:direct). -/
def Initial (c : Claims d D R) (V : X → X → D → D → Bool) : Prop :=
  ∀ z b e, V (a.crossPair z).1 (a.crossPair z).2 b e →
    c.tell (d.back z.1) z.2.2 0 b = c.tell z.1 z.2.1 0 e

/-- Half the dual comparison cost of the two initial claims (sec:direct). -/
def crossTerm (z : T × R × R) :=
  Stack.dual S (a.crossPair z).1 (a.crossPair z).2
    (c.tell (d.back z.1) z.2.2 0) (c.tell z.1 z.2.1 0)/2

/-- Link successful decoder disagreement to the initial errors and their cross comparison
(sec:direct). -/
theorem compare_first (z : T × R × R) :
    √(a.compared S P Q z) ≤ √((a.trackR S P c z.1 z.2.1).bad 0)+
      √(a.crossTerm S c z)+√((a.trackL S Q c (d.back z.1) z.2.2).bad 0) := by
  let H := predict (P (d.addr z.1)) (d.ok (d.addr z.1)) (d.start z.1)
  let K := predict (Q (d.addr (d.back z.1))) (d.ok (d.addr (d.back z.1))) (d.start (d.back z.1))
  let F' := readR (ι:=ι) (S.Q (a.crossPair z).2) (c.tell z.1 z.2.1 0)
  let G' := readL (κ:=κ) (S.P (a.crossPair z).1) (c.tell (d.back z.1) z.2.2 0)
  let v := S.v (a.crossPair z).2
  let u := S.u (a.crossPair z).1
  have h := two_success H.onLeft K.onRight v u F' G' (tensor_across H K)
    (readR_S ..) (readL_S ..) (tensor_across _ _) (tensor_across _ _)
  rw [add_comm v u,dist_symm F' G' v u (reads _ _ _ _).symm] at h
  simp only [trackL,trackR,PathMass.measured,c.first,HS.fail_left,HS.fail_right,
    Stack.mismatch,all_labels]
  exact h

omit [Fintype L] in
/-- Pay the average initial comparison using the cross entry of the ledger (sec:direct). -/
theorem cross_mean (h : a.Initial c V) :
    a.two.E (a.crossTerm S c) ≤ t.TB*(Menu.ledger S t).B := by
  rw [← a.cross_fee S,← a.two.scale]
  exact a.two.mono fun z =>
    Stack.cross f S (a.crossPair z).1 (a.crossPair z).2
      (c.tell (d.back z.1) z.2.2 0) (c.tell z.1 z.2.1 0) (h z)

/-- Bound mean successful mismatch by the trajectory radius and the cross price (sec:direct). -/
theorem success_bar (h : a.Initial c V) :
    a.two.E (a.compared S P Q) ≤
    (2*(a.paths S P Q c).radius+√(t.TB*(Menu.ledger S t).B))^2 := by
  refine mean_success a.two (d:=a.crossTerm S c)
    (fun z => (a.trackR S P c z.1 z.2.1).bad_nn 0)
    (fun z => (a.trackL S Q c (d.back z.1) z.2.2).bad_nn 0)
    (fun z => div_nonneg (Stack.dist_nn _ _ _ _) (by norm_num))
    (fun z => sq_nonnegative _) (sqrt_nonneg _) ?_ (a.cross_mean S c h)
    (a.compare_first S P Q c)
  rw [a.two_first (fun i r => (a.trackR S P c i r).bad 0),
    a.two_second (fun i r => (a.trackL S Q c i r).bad 0),add_comm,← path_bad]
  exact (a.paths S P Q c).covered 0

end Sampler
#print axioms Sampler.compare_first
#print axioms Sampler.success_bar
end MIPStar.GapFormal.ScalePrice
