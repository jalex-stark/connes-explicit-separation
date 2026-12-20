import Connes.GapFormal.WirePerfect

/-! Dinur/paper/costscaleprice.tex. Assemble the complete capped game
from the previous game and the line and polynomial constructions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
variable [Nonempty F]

namespace Protocol
variable (e : Protocol X Y F)

variable {L I J : Type} [Fintype I] [Fintype J] [DecidableEq F]
  (d : Decoder.Addresses X Y L L I J Weight F)

variable (b : e.Book d)
variable [Fintype L] [Nonempty L] [Nonempty X]

/-- sec:scaleprice. Realize the trial with the protocol codec and its synchronous strategy. -/
theorem result_trial (n : Sizes X Y F)
    (hd : FiniteOdds d.anchors.sample)
    (hl : ∀ z, FiniteOdds (e.lines z)) (hb : FiniteOdds e.batches)
    (hp : Coupled e.usual e.usual e.together W.s₀)
    (hj : Coupled e.usual e.batches e.packed W.sj)
    (hr : HS.Collision (Draw.uniform F) e.eval W.rootError)
    (ht : HS.Collision (Draw.uniform Index) e.hash W.collision)
    {Z D : Type} [Fintype D] (S : Synchronous Z D)
    (q : Site X Y → Z) (read : Site X Y → D → L)
    (h : Accurate d S q read)
    (u : (e.sampler d).Recovers (e.claims d b) (e.pointTest d b)) :
    HasTrial := by
  obtain ⟨c,hk,hc⟩ := n.codec
  exact (e.sampler d).from_recovery_trial (e.claims d b) (e.pointTest d b)
    (e.prefixTests d b hr ht) d.sound (e.valid d hp hj) (e.initial d b) (e.passive d)
    (e.rational d hd hl hb) c (by rw [hk]; exact e.profile_law d)
    (e.compares _) (e.perfect d b S q read h) (e.visible _ hc) u

/-- No cost or inspection premise remains at the terminal game. The operator premise is confined
to local polynomial recovery (sec:scaleprice). -/
theorem result (n : Sizes X Y F)
    (hd : FiniteOdds d.anchors.sample)
    (hl : ∀ z, FiniteOdds (e.lines z)) (hb : FiniteOdds e.batches)
    (hp : Coupled e.usual e.usual e.together W.s₀)
    (hj : Coupled e.usual e.batches e.packed W.sj)
    (hr : HS.Collision (Draw.uniform F) e.eval W.rootError)
    (ht : HS.Collision (Draw.uniform Index) e.hash W.collision)
    {Z D : Type} [Fintype D] (S : Synchronous Z D)
    (q : Site X Y → Z) (read : Site X Y → D → L)
    (h : Accurate d S q read)
    (u : (e.sampler d).Recovers (e.claims d b) (e.pointTest d b)) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 :=
  HasTrial.pack (result_trial e d b n hd hl hb hp hj hr ht S q read h u)

end Protocol
#print axioms Protocol.result_trial
#print axioms Protocol.result
end MIPStar.GapFormal.ScalePrice.Wire
