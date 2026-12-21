import Connes.GapFormal.EncodingSource

/-! A Scale Price slot built with the actual line, batch and sum-check tests. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Connes.Dinur SecantRun Image Moving
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4096

/-- A particular trial, with its actual prompt and reply types and its codec. -/
structure Run (X D : Type) [Fintype X] [Fintype D] where
  G : Game X X D D
  code : Codec widths X D
  slot : Slot G code code
  bound : (G.pow 4048).qValue ≤ 4992542905/9998852543

namespace Wire.Protocol
variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F] [Nonempty F]
  (e : Protocol X Y F) {L I J : Type} [Fintype I] [Fintype J] [DecidableEq F]
  (d : Decoder.Addresses X Y L L I J Weight F) (b : e.Book d)
  [Fintype L] [Nonempty L] [Nonempty X]

/-- Keep the physical menu and protocol predicate, choosing the codec only once. -/
def run (n : Sizes X Y F)
    (hd : FiniteOdds d.anchors.sample)
    (hl : ∀ z, FiniteOdds (e.lines z)) (hb : FiniteOdds e.batches)
    (hp : Coupled e.usual e.usual e.together W.s₀)
    (hj : Coupled e.usual e.batches e.packed W.sj)
    (hr : HS.Collision (Draw.uniform F) e.eval W.rootError)
    (ht : HS.Collision (Draw.uniform Index) e.hash W.collision)
    (mir : Mirrors e.verify)
    (u : (e.sampler d).Recovers (e.claims d b) (e.pointTest d b)) :
    Run (Prompt X Y F) (Reply F) := by
  let c := n.codec.choose
  have law : (e.sampler d).menu.Profile c.kind := by
    rw [show c.kind = kind from n.codec.choose_spec.1]
    exact e.profile_law d
  have ha := e.valid d hp hj
  have t : Slot ((e.sampler d).menu.physical e.verify) c c :=
    Menu.slot ha.menu_valid (e.rational d hd hl hb).odds c law (e.compares _) mir
      (e.visible _ n.codec.choose_spec.2)
  have s := (e.sampler d).estimates (e.claims d b) (e.pointTest d b)
    (e.prefixTests d b hr ht) d.sound ha (e.initial d b) (e.passive d) u
  exact ⟨_,c,t,scaled_power t.nz t.comparison
    (fun i => Menu.inspected ha.menu_valid law.typed i (s i))⟩

end Wire.Protocol
end MIPStar.GapFormal.ScalePrice
end

/-! Instantiate Scale Price with the cubic source and retain the physical verifier. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Connes.Dinur SecantRun Image
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4096

namespace Codes
open Wire SumTest Curve Finset Module Lists Grove Channel

variable {F X Y I J : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
  [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Nonempty X]

/-- Choose finite code data before the packet step. Only the proof of perfection uses
the synchronous strategy. -/
def Source.run (g : Source X Y I J F) (n : Sizes X Y F) :
    Run (Prompt X Y F) (Reply F) := by
  let s := Classical.choice (Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 18) ≤ Fintype.card F by rw [n.field]; norm_num))
  let E := Classical.choice (Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 15) ≤ Fintype.card F by rw [n.field]; norm_num))
  let p := (capacity s E n.field).choose
  have cp : Capacity s E p := (capacity s E n.field).choose_spec
  let b := (Hash.exists_bundle n.field).choose
  let m := (Lists.weights F n.field).choose
  have hm := (Lists.weights F n.field).choose_spec
  let r := (Lists.hashes F n.field).choose
  let e := g.gamePlan s E p m b r
  let d := g.addresses s E p m hm
  let v := g.book s E p m hm b r
  have h : b.Recovers s := by
    have q := n.field
    obtain ⟨k,hk⟩ := (Hash.exists_bundle q).choose_spec
    refine recovery s b q ?_
    intro ι κ _ _ _ _ M N u w ξ
    exact price ξ M N u w q (trace_bound q s b M u) (trace_bound q s b N w)
      (averaged_price ξ M N b s k hk) (design b s q)
  refine e.run d v n (g.rational s E p m hm) (b.rationalLines s) (b.rationalBatch s)
    (Curve.P (chart s) e n.field rfl)
    (Curve.J b.slots b.law (chart s) e n.field rfl rfl rfl)
    (report_collision n.field) (Lists.hashes F n.field).choose_spec ?_
    (e.recovers d v (g.recover s E p m hm b r h))
  obtain ⟨Z,D,hD,S,q,l,hq⟩ := g.complete s E p m hm cp
  exact e.perfect d v S q l hq

end Codes

open Wire
/-- The control maps of Feed.equip, with the two extension fields fixed. -/
def fromFields (F K : Type) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hf : Fintype.card F = 2^18) (hk : Fintype.card K = 1024) :
    Run (Prompt (Second.X K) (Second.Y K) F) (Reply F) := by
  have t := Feed.equip hf (Second.names hk)
  exact (Encoding.source t.choose t.choose_spec).run (Encoding.widths t.choose)

end MIPStar.GapFormal.ScalePrice
end

/-! The Scale Price game, with all bounds on the named table. -/
noncomputable section
namespace MIPStar.GapFormal
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

namespace ScalePrice
open Wire
local instance bigField : Fintype (GaloisField 2 18) := Fintype.ofFinite _
local instance smallField : Fintype (GaloisField 2 10) := Fintype.ofFinite _

/-- Use the 18-bit evaluation field and 10-bit address field in the preceding construction. -/
def chosenRun :=
  fromFields (GaloisField 2 18) (GaloisField 2 10)
    (by rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)])
    (by rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]; norm_num)

variable {X D : Type} [Fintype X] [Fintype D] [Nonempty X]

theorem Run.trial (s : Run X D) : HasTrial :=
  ⟨X,D,_,_,s.G,s.code,inferInstance,s.slot,s.bound⟩

/-- The power and both value bounds for this particular capped table. -/
theorem Run.spec (s : Run X D) :
    let C := s.slot.packet 4048 2060302 1268503
    (s.G.pow 4048).qValue ≤ 4992542905/9998852543 ∧ C.coValue = 1 ∧
    C.qValue ≤ 4992542905/9998852543 + 4 * Real.exp (-(87/10)) ∧
    C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
    C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
    messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 := by
  have t := s.slot.packed tails s.bound
  rw [show 2060302+1 = (2060303:ℕ) by rfl] at t
  obtain ⟨co,q,hx,hy,ha,hb⟩ := t
  have r := q.trans_lt cutoff
  exact ⟨s.bound,co,q,r,r.trans (by norm_num),hx,hy,ha,hb,
    scale_caps (s.slot.packet 4048 2060302 1268503) hx hy ha hb⟩

end ScalePrice
open ScalePrice
attribute [local instance] bigField smallField

/-- Integer description of the capped product on this run's physical question law. -/
def scalePriceGame : CGame := chosenRun.slot.packet 4048 2060302 1268503

theorem scalePriceGame_spec :
    let C := scalePriceGame
    C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 := by
  obtain ⟨_,co,_,h⟩ := chosenRun.spec
  exact ⟨co,h⟩

end MIPStar.GapFormal
