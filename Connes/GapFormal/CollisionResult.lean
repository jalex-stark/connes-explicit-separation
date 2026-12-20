import Connes.GapFormal.DecodePrices

/-! costscaleprice.tex. Only the classical collision estimate and sized cubic source remain. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Lists Signal Connes.Dinur.BridgeJoin
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]

open Grove Channel

/-- Transfer the classical collision theorem to the sorted operator score (sec:scaleprice). -/
theorem collision_score (s : Fin 18 ↪ F) (h : Decode.Collision F) : LocalScore s := by
  intro b ι _ _ M m
  apply Score.scored m
  intro R p g a
  have c := Decode.charged s b M p g
  obtain ⟨k,t,u,v,w,z⟩ := h (Decode.measured M p g) (c.trans a)
  rw [Decode.hit_eq s b M p g] at w
  exact ⟨k,t,u,v,w,z.trans ((Decode.loss_le _).trans c)⟩

variable [Nonempty X] [CharP F 2] (g : Source X Y I J F)
include g in
/-- sec:scaleprice. Select the evaluation directions and transfer classical collision recovery
to the score. -/
theorem from_collision_trial (n : Sizes X Y F) (h : Decode.Collision F) :
    HasTrial := by
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 18) ≤ Fintype.card F by rw [n.field]; norm_num)
  exact from_score_trial s g n (collision_score s h)

include g in
/-- Cap the trial from `from_collision_trial` and count all four messages in sec:scaleprice. -/
theorem from_collision (n : Sizes X Y F) (h : Decode.Collision F) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 :=
  HasTrial.pack (from_collision_trial g n h)

#print axioms collision_score
#print axioms from_collision_trial
#print axioms from_collision
end MIPStar.GapFormal.ScalePrice.Codes
