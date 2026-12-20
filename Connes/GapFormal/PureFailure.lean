import Connes.GapFormal.ExamTerms

/-! Dinur/paper/costdirect.tex. Transfer decoder failure from the
displaced center to the midpoint of the two line means. -/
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

open Stack

omit [DecidableEq ι] in
/-- A projected norm changes by at most the distance between the two vectors (sec:direct). -/
lemma orth_drift {J : Op ι} (h : Orth J) (u v : ι → ℂ) :
    √(N₂ (J *ᵥ u)) ≤ √(N₂ (J *ᵥ v))+√(N₂ (u-v)) := by
  have e := vector_add (J *ᵥ v) (J *ᵥ (u-v))
  rw [← mulVec_add,add_comm v,sub_add_cancel] at e
  exact (sqrt_le_iff.mpr ⟨by positivity,e⟩).trans
    (add_le_add_right (sqrt_le_sqrt (h.contract _)) _)

omit [Nonempty X] in
/-- The mean decoder failure mass is nonnegative (sec:direct). -/
lemma fail_pos (i : A) (u) : 0 ≤ failureAt P Q d i u :=
  div_nonneg (add_nonneg (sq_nonnegative _) (sq_nonnegative _)) (by norm_num)

omit [Nonempty X] in
/-- The root mean failure changes by at most the vector displacement (sec:direct). -/
lemma fail_move (i : A) (u v) :
    √(failureAt P Q d i u) ≤ √(failureAt P Q d i v)+√(N₂ (u-v)) := by
  let J : Bool → Op (ι × κ) := fun o =>
    if o then Decoder.failR (Q i) (d.ok i) else Decoder.failL (P i) (d.ok i)
  have e (o) : Orth (J o) := by
    cases o
    · exact Decoder.left_orth _ _
    · exact Decoder.right_orth _ _
  have h := coin.lift_add (f:=fun o => N₂ (J o *ᵥ u))
    (u:=fun o => N₂ (J o *ᵥ v)) (v:=fun _ => N₂ (u-v))
    (fun o => orth_drift (e o) u v) (fun _ => sq_nonnegative _) (fun _ => sq_nonnegative _)
  rw [coin.const] at h
  simpa only [coin_E,J,Bool.false_eq_true,if_false,if_true,failureAt] using h

/-- Transfer the failure price from the displaced center to the pure line midpoint (sec:direct). -/
theorem pure_failure {C : A → ι × κ → ℂ} (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) :
    √(d.sample.E (fun i => failureAt P Q d (d.addr i) (a.pure S i))) ≤
    (1+W.centerDrift t)*(Menu.ledger S t).radius (t:=t) := by
  have e := d.sample.lift_add (fun i => fail_move P Q (d:=d) (d.addr i)
    (a.pure S i) (C (d.addr i))) (fun _ => fail_pos ..) (fun _ => sq_nonnegative _)
  rw [add_mul,one_mul]
  exact e.trans (add_le_add (sqrt_le_sqrt (a.failure_price S P Q ha hc hp))
    (a.from_pure S ha hc))

end Sampler
#print axioms Sampler.orth_drift
#print axioms Sampler.fail_move
#print axioms Sampler.pure_failure
end MIPStar.GapFormal.ScalePrice
