import Connes.GapFormal.SamplerCenter

/-! Dinur/paper/costreuse.tex, specializing the three-event argument to
the address and full marginals of the terminal sampler. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 400000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

namespace Sampler
variable (a : Sampler d X R)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq) f.price ι κ)

open Real
variable [Fintype L] (P : A → Projectors L ι) (Q : A → Projectors L κ)

variable {C : A → ι × κ → ℂ}

/-- Charge the sum of the two oriented decoder failure masses (sec:reuse). -/
theorem both_failures (ha : a.Valid) (hc : a.Centers S C) (hp : a.DecoderLoss S P Q C) :
    a.two.E (fun z => N₂ (d.missL P z.1 *ᵥ C (d.addr z.1)))+
    a.two.E (fun z => N₂ (d.missR Q (d.back z.1) *ᵥ C (d.addr (d.back z.1)))) ≤
      2*t.T*(Menu.ledger S t).mixed := by
  have h := a.failure_price S P Q ha hc hp
  rw [a.two_addr (fun i => N₂ (d.missL P i *ᵥ C (d.addr i))),
    a.two_back (fun i => N₂ (d.missR Q i *ᵥ C (d.addr i)))]
  simp only [failureAt,div_eq_mul_inv,d.sample.scale',d.sample.add] at h
  unfold Anchors.missL Anchors.missR
  linarith only [h]

variable [Fintype F] [DecidableEq F]

omit [Nonempty X] in
/-- At a common vector both failures and successful disagreement cover the address gap
(sec:reuse). -/
theorem cover_three (hs : d.Sound) (u : ι × κ → ℂ) :
    W.γ*N₂ u ≤ a.two.E (fun z => N₂ (d.missL P z.1 *ᵥ u))+
      a.two.E (fun z => N₂ (d.missR Q (d.back z.1) *ᵥ u))+
      a.two.E (fun z => N₂ (d.mismatch P Q z.1 *ᵥ u)) := by
  rw [← a.two.add,← a.two.add]
  exact (hs _ _ P Q u).trans_eq (a.two_addr (d.score P Q u)).symm

/-- Local success comparison on the sampled full vectors (sec:reuse). -/
def compared (z : T × R × R) := N₂ (d.mismatch P Q z.1 *ᵥ
  ((1/2:ℝ) • (S.u (a.crossPair z).1+S.v (a.crossPair z).2)))

/-- Reduction to the transcript, decoder failure and two-success estimates (sec:reuse). -/
theorem detect (hs : d.Sound) (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) {r y : ℝ} (ht : (Menu.ledger S t).Transcript t r y)
    (hu : a.two.E (a.compared S P Q) ≤ (2*r+√(t.TB*(Menu.ledger S t).B))^2) :
    Nonempty (Detection t (Menu.ledger S t) (N₂ (Menu.center S)) (Menu.spread S)) := by
  exact a.margins.detection (T:=T × R × R) (t:=t) (l:=fun z => a.loc z.1)
    (r:=fun z => a.loc (d.back z.1)) (Menu.ledger S t) S.u S.v
    (fun z : T × R × R => d.missL P z.1) (fun z : T × R × R => d.missR Q (d.back z.1))
    (fun z : T × R × R => d.mismatch P Q z.1)
    (fun z : T × R × R => C (d.addr z.1)) (fun z : T × R × R => C (d.addr (d.back z.1)))
    (fun z : T × R × R => Decoder.left_orth (P (d.addr z.1)) (d.ok (d.addr z.1)))
    (fun z : T × R × R => Decoder.right_orth (Q (d.addr (d.back z.1))) (d.ok (d.addr (d.back z.1))))
    (fun z : T × R × R => Stack.mismatch_orth (P (d.addr z.1)) (Q (d.addr (d.back z.1)))
      (d.ok (d.addr z.1)) (d.ok (d.addr (d.back z.1))) (d.start z.1) (d.start (d.back z.1)))
    (fun z : T × R × R => hc.move (d.addr z.1)) (fun z : T × R × R => hc.move (d.addr (d.back z.1)))
    ht (a.cover_three P Q hs (Menu.center S)) (a.both_failures S P Q ha hc hp) hu

end Sampler
#print axioms Sampler.both_failures
#print axioms Sampler.cover_three
#print axioms Sampler.detect
end MIPStar.GapFormal.ScalePrice
