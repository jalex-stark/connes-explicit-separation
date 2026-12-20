import Connes.GapFormal.ExamTerms

/-! Dinur/paper/costdirect.tex, last claim on the full vector.
The line and the decoder on the same side need not commute. -/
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

/-- First compare on the line midpoint and full vector, then pay the movement to the actual line
(sec:direct). -/
theorem terminal_bound (z) :
    √(a.terminal S P Q c z) ≤ √(a.auxiliary S P Q c p z)+√(a.second S c p z)+
    (1/2+1/√2)*√(a.displacement S z)+√(a.fourth S c p z)+√(a.fifth S z)/2 := by
  rcases z with ⟨i,r,x,y,o⟩
  cases o
  · let H := predict (Q (d.addr i)) (d.ok (d.addr i)) (c.truth i r (Fin.last 18))
    let K := readL (κ:=κ) (S.P (a.full i r)) (c.tell i r (Fin.last 18))
    let B := readL (κ:=κ) (S.P y) (p.value i r)
    let E := readR (ι:=ι) (S.Q x) (p.value i r)
    have e := last_vector H.onRight K (S.v x) (S.u (a.full i r)) (a.pure S i) B E
      (readL_S ..) (readR_S ..) (readL_S ..) (tensor_across _ _).symm
      (tensor_across _ _).symm (reads _ _ _ _)
    rw [miss_symm H.onRight K (tensor_across _ _).symm,
      miss_symm H.onRight B (tensor_across _ _).symm,
      dist_symm E K _ _ (reads _ _ _ _).symm,flip_sub (S.v x) (S.u _)] at e
    simp only [terminal,auxiliary,extraR,second,meeting,displacement,fourth,fifth,
      Bool.false_eq_true,if_false,trackL,PathMass.measured,HS.fail_left,Stack.mismatch,all_labels]
    exact e
  · let H := predict (P (d.addr i)) (d.ok (d.addr i)) (c.truth i r (Fin.last 18))
    let K := readR (ι:=ι) (S.Q (a.full i r)) (c.tell i r (Fin.last 18))
    let B := readR (ι:=ι) (S.Q y) (p.value i r)
    let E := readL (κ:=κ) (S.P x) (p.value i r)
    have e := last_vector H.onLeft K (S.u x) (S.v (a.full i r)) (a.pure S i) B E
      (readR_S ..) (readL_S ..) (readR_S ..) (tensor_across _ _)
      (tensor_across _ _) (reads _ _ _ _).symm
    rw [miss_symm B E (reads _ _ _ _).symm] at e
    simp only [terminal,auxiliary,extraL,second,meeting,displacement,fourth,fifth,
      if_true,trackR,PathMass.measured,HS.fail_right,Stack.mismatch,all_labels]
    exact e

end Sampler
#print axioms Sampler.terminal_bound
end MIPStar.GapFormal.ScalePrice
