import Connes.GapFormal.DilationLoss

/-! Dinur/paper/costdecode.tex eq:target and eq:cutoff. The two
needed local inequalities for the same POVMs on the original spaces. -/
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
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq0 : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq0) f.price ι κ)

open Real Enlarge
variable [Fintype L] [DecidableEq F] (c : Claims d D R) (p : a.PointTest c V)
  (M : A → POVM L ι) (N : A → POVM L κ)

/-- Mean prediction error of the two original decoder POVMs against the line reports (eq:target). -/
def predError (i : T) (u : ι × κ → ℂ) :=
  a.data.E fun z => (a.through i z).E fun y =>
    (wrongR (N:=N (d.addr i)) (d.ok (d.addr i)) u (S.P y)
      (c.truth i z (Fin.last 18)) (p.value i z)+
     wrongL (M:=M (d.addr i)) (d.ok (d.addr i)) u (S.Q y)
      (c.truth i z (Fin.last 18)) (p.value i z))/2

/-- Both laws refer to the actual verifier. Testing more equalities can be handled by
monotonicity in its two rejection probabilities (eq:target). -/
structure Recovery : Prop where
  loss : ∀ i u, Enlarge.fail (M i) (N i) (d.ok i) u ≤ (a.atAddr i).jointCost S u
  cutoff : ∀ i u, (1-W.cutoff)*√(a.predError S c p M N i u) ≤
    √2*W.lineCut*√((a.loc i).pointCost S u)+
    W.cutoff*√(Enlarge.fail (M (d.addr i)) (N (d.addr i)) (d.ok (d.addr i)) u)

variable [Fintype F] [DecidableEq D] (b : D)
  (l : Dilation L ι ι) (r : Dilation L κ κ)
  {P : A → Projectors L (Fin l.n)} {Q : A → Projectors L (Fin r.n)}
  (hp : ∀ i, Pull l (M i) (P i)) (hq : ∀ i, Pull r (N i) (Q i))

omit [Fintype F] [DecidableEq F] in
/-- Lift a chosen family of centers through both isometries (eq:target). -/
theorem moved_centers {C : A → ι × κ → ℂ} (hc : a.Centers S C) :
    a.Centers (bigger l r b S) (fun i => vec l r (C i)) := by
  constructor
  · intro i
    rw [Enlarge.joint,Enlarge.costs]
    exact hc.joint i
  · intro i
    simp only [LocalTests.varAt,LocalTests.mid,middle,diff,len,variation]
    exact hc.move i
  · intro i
    simp only [LocalTests.lineMid,middle,diff,len,costs]
    exact hc.line i

include hp hq

omit [Fintype F] [DecidableEq D] [DecidableEq F] [Nonempty X] in
/-- Recover the original failure payment by compression (eq:target). -/
lemma failure_pull (i) (u) :
    failureAt P Q d i (vec l r u) = Enlarge.fail (M i) (N i) (d.ok i) u :=
  fail_eq _ _ (hp _) (hq _)

/-- Recover the original prediction error by compression (eq:target). -/
lemma wrong_pull (i) (u) :
    a.extraAt (bigger l r b S) P Q c p i (vec l r u) = a.predError S c p M N i u := by
  refine a.data.cong fun z => Draw.cong _ fun y => ?_
  unfold extraR extraL
  rw [bigger]
  simp only
  rw [wrong_right _ _ (hq (d.addr i)) b (S.P y) _ _ l,
    wrong_left _ _ (hp (d.addr i)) b (S.Q y) _ _ r]

/-- Transfer both decoder estimates to the common projective realization (eq:target). -/
theorem recovery_pull {C : A → ι × κ → ℂ} (h : a.Recovery S c p M N) :
    a.DecoderLoss (bigger l r b S) P Q (fun i => vec l r (C i)) ∧
    a.Cutoff (bigger l r b S) P Q c p := by
  constructor
  · intro i
    rw [failure_pull M N l r hp hq,Enlarge.joint]
    exact h.loss _ _
  · intro i
    dsimp only [pure,LocalTests.lineMid]
    rw [middle,wrong_pull a S c p M N b l r hp hq,failure_pull M N l r hp hq,
      LocalTests.pointCost,same_reject]
    exact h.cutoff _ _

end Sampler
#print axioms Sampler.Recovery
#print axioms Sampler.moved_centers
#print axioms Sampler.recovery_pull
end MIPStar.GapFormal.ScalePrice
