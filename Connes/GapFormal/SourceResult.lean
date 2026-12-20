import Connes.GapFormal.SourceBook

/-! Dinur/paper/costscaleprice.tex. Reduce the final theorem to
the independent-address game with cubic records, the information
set and the two local operator estimates. -/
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

namespace Source
variable [Nonempty X] [CharP F 2] (g : Source X Y I J F) (s : Fin 18 ↪ F)
    (E : Fin 15 ↪ F) (p : Cell ↪ Grid) (b : Bundle F)

include g
/-- sec:scaleprice. Choose the prefix weights and hashes, then use the two incidence
comparisons. -/
theorem finish_trial (n : Sizes X Y F) (cp : Capacity s E p) (h : b.Recovers s) :
    HasTrial := by
  obtain ⟨m,hm⟩ := Lists.weights F n.field
  obtain ⟨r,hr⟩ := Lists.hashes F n.field
  obtain ⟨Z,D,hD,S,q,l,hq⟩ := g.complete s E p m hm cp
  let e := g.gamePlan s E p m b r
  let d := g.addresses s E p m hm
  let v := g.book s E p m hm b r
  exact e.result_trial d v n (g.rational s E p m hm)
    (b.rationalLines s) (b.rationalBatch s)
    (Curve.P (chart s) e n.field rfl)
    (Curve.J b.slots b.law (chart s) e n.field rfl rfl rfl)
    (report_collision n.field) hr S q l hq
    (e.recovers d v (g.recover s E p m hm b r h))

/-- Cap the trial from `finish_trial` and count all four messages in sec:scaleprice. -/
theorem finish (n : Sizes X Y F) (cp : Capacity s E p) (h : b.Recovers s) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 :=
  HasTrial.pack (finish_trial g s E p b n cp h)

end Source
#print axioms Source.finish_trial
#print axioms Source.finish
end MIPStar.GapFormal.ScalePrice.Codes
