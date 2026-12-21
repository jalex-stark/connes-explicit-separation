import Connes.GapFormal.WidePairs

/-! costscaleprice.tex, sec:scaleprice. All soundness steps after the cubic source. -/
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

variable [CharP F 2]

omit [CharP F 2] in
/-- The actual scalar readings satisfy the required collision dichotomy (sec:scaleprice). -/
lemma scalar_collisions (s : Fin 18 ↪ F) (b : Bundle F) (q : Fintype.card F = 2^18) :
    Prompt.Rare (chart s) (b.geometry s) := by
  intro w
  have l (t : F) (x : Word F) :
      (b.geometry s).scalar (point (chart s) w t) x = evalAt (n:=14) t x := by
    simp only [Bundle.geometry,Codes.scalar,point,LinearEquiv.apply_symm_apply,param]
  intro x y k
  simpa only [l,q,Nat.cast_pow,Nat.cast_ofNat,Grove.h,
    show (2:ℝ)^18 = 262144 by norm_num] using (Wire.collision 14 x y k)

/-- Turn classical collision recovery into the local trace estimate.
The same dichotomy on scalar readings enters the joint and harmonic bounds
(sec:scaleprice). -/
theorem trace_bound (q : Fintype.card F = 2^18) (s : Fin 18 ↪ F) (b : Bundle F)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Instruments F ι)
    (m : Player (scan (b.geometry s) M) (report s)) : TraceBound m := by
  have r := scalar_collisions s b q
  refine Ramp.from_joint _ m (Flow.static_from_tests m ?_ (Harmonic.price _ _ M rfl r q))
    (Prompt.joint _ _ M rfl r q)
  apply Score.scored m
  intro R p g a
  have c := Decode.charged s b M p g
  obtain ⟨k,t,u,v,w,z⟩ := Correction.collision q (Decode.measured M p g) (c.trans a)
  rw [Decode.hit_eq s b M p g] at w
  exact ⟨k,t,u,v,w,z.trans ((Decode.loss_le _).trans c)⟩

variable [Nonempty X] (g : Source X Y I J F)
include g in
/-- sec:scaleprice. Apply the proved collision bound to a cubic source of the stated size.
Select the evaluation directions and a compatible bundle of masks for the same field. -/
theorem from_cubic_trial (n : Sizes X Y F) : HasTrial := by
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 18) ≤ Fintype.card F by rw [n.field]; norm_num)
  obtain ⟨b,k,hk⟩ := Hash.exists_bundle n.field
  refine from_source_trial g n s b (recovery s b n.field ?_)
  intro ι κ _ _ _ _ M N m r v
  exact price v M N m r n.field (trace_bound n.field s b M m) (trace_bound n.field s b N r)
    (averaged_price v M N b s k hk) (design b s n.field)

end MIPStar.GapFormal.ScalePrice.Codes
