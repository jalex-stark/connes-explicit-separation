import Connes.GapFormal.PrefixRules

/-! Dinur/paper/costdirect.tex eq:Efull. Pay for an actual correction
by a full vs polynomial test, in each physical orientation. -/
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

variable {M U Z H B : Type} [Fintype M] [Fintype U] [Fintype Z] [Fintype H]
  [Fintype B] [DecidableEq M] [DecidableEq B]
variable (h : a.PrefixRules c V M U Z H B)

namespace PrefixRules
/-- Incoming claim, outgoing claim and tag extracted from a full reply (eq:Efull). -/
def triple (i : T) (j : Fin 18) (u : U) (z : Z × H) (x : D) :=
  ((c.tell i (h.join j u z) j.castSucc x,c.tell i (h.join j u z) j.succ x),
    h.readHash i (h.join j u z) j x)

/-- Read the same three fields from a short polynomial reply (eq:Efull). -/
def read (i : T) (j : Fin 18) (u : U) (z : Z × H) (y : D) :=
  HS.jointLabel (HS.fields h.total (h.eval j)) h.tag z (h.report i j u y)

end PrefixRules

/-- Stage payment when the full prompt is on the left (eq:Efull). -/
def billL (i : T) (r : R) (j : Fin 18) :=
  HS.stageBill f S (a.full i r) (a.short i r j)

/-- Prove the conditional stage bound with the full prompt on the left (eq:Efull). -/
theorem hiddenL (sep : Signal.Separate S) (i : T) (j : Fin 18) (u : U) :
    StageBound f.TK
      ((h.future.product h.key).E fun z => a.billL S i (h.join j u z) j)
      ((h.future.product h.key).E fun z => (a.trackL S Q c i (h.join j u z)).bad j.castSucc)
      ((h.future.product h.key).E fun z => (a.trackL S Q c i (h.join j u z)).edge j) := by
  refine ⟨Draw.nn _ (fun z => HS.bill_nn ..),Draw.nn _ (fun z => PathMass.bad_nn ..),?_⟩
  let x := fun z => a.full i (h.join j u z)
  let y := h.prev i j u
  have e := HS.Collision.prefix_estimate h.total (h.eval j) (d.ok (d.addr i))
    (h.trueP i j u) (HS.flipped (Q (d.addr i)))
    (HS.flipped (HS.coarse (S.Q y).toProjectors (h.report i j u)))
    (fun z => (S.P (x z)).toProjectors) (PrefixRules.triple a c h i j u)
    (fun z => (HS.rect (S.u (x z)))) (HS.rect (S.v y))
    (f.short.funds.pos.trans f.short.funds.cost).le
    (fun z => a.billL S i (h.join j u z) j) (h.roots j) h.list (by
      intro z
      simp only [HS.report_eq,billL,h.same]
      exact HS.full_left f S (x z) y (PrefixRules.triple a c h i j u z)
        (PrefixRules.read a c h i j u z)
        sep (fun b e => h.matched i j u z b e))
  simpa only [trackL,PathMass.measured,HS.correction,h.inEq,h.outEq,
    PrefixRules.triple,x] using e

/-- Stage payment when the full prompt is on the right (eq:Efull). -/
def billR (i : T) (r : R) (j : Fin 18) :=
  HS.stageBill f S (a.short i r j) (a.full i r)

/-- Prove the conditional stage bound with the full prompt on the right (eq:Efull). -/
theorem hiddenR (sep : Signal.Separate S) (i : T) (j : Fin 18) (u : U) :
    StageBound f.TK
      ((h.future.product h.key).E fun z => a.billR S i (h.join j u z) j)
      ((h.future.product h.key).E fun z => (a.trackR S P c i (h.join j u z)).bad j.castSucc)
      ((h.future.product h.key).E fun z => (a.trackR S P c i (h.join j u z)).edge j) := by
  refine ⟨Draw.nn _ (fun z => HS.bill_nn ..),Draw.nn _ (fun z => PathMass.bad_nn ..),?_⟩
  let x := fun z => a.full i (h.join j u z)
  let y := h.prev i j u
  have e := HS.Collision.prefix_estimate h.total (h.eval j) (d.ok (d.addr i))
    (h.trueP i j u) (HS.flipped (P (d.addr i)))
    (HS.flipped (HS.coarse (S.P y).toProjectors (h.report i j u)))
    (fun z => (S.Q (x z)).toProjectors) (PrefixRules.triple a c h i j u)
    (fun z => (HS.rect (S.v (x z)))ᵀ) (HS.rect (S.u y))ᵀ
    (f.short.funds.pos.trans f.short.funds.cost).le
    (fun z => a.billR S i (h.join j u z) j) (h.roots j) h.list (by
      intro z
      simp only [HS.report_eq,billR,h.same]
      exact HS.full_right f S y (x z) (PrefixRules.read a c h i j u z)
        (PrefixRules.triple a c h i j u z)
        sep (fun b e => h.opposite i j u z e b))
  simpa only [trackR,PathMass.measured,HS.correction,h.inEq,h.outEq,
    PrefixRules.triple,x] using e

end Sampler
#print axioms Sampler.hiddenL
#print axioms Sampler.hiddenR
end MIPStar.GapFormal.ScalePrice
