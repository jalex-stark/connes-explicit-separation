import Connes.GapFormal.GeometryInput

/-! Dinur/paper/costprices.tex. Compare the local raw losses
of costdecode.tex to the actual verifier on any common vector. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Wire
variable {X Y F L ι κ : Type} [Fintype F] [Nonempty F] [DecidableEq F]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype L]
open Real

namespace Protocol
variable [Fintype X] [Fintype Y] [Nonempty X] (e : Protocol X Y F)
variable {I J : Type} [Fintype I] [Fintype J]
  (d : Decoder.Addresses X Y L L I J Weight F)

variable {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  (S : Exposure ((e.sampler d).menu.game e.verify q hq) f.price ι κ)
  (i : Site X Y) (u : ι × κ → ℂ)

/-- Extract left line and batch measurements from the exposed replies (sec:prices). -/
def fromL : Instruments F ι where
  line w := BridgeHybrid.group (S.P (line i w)).toProjectors Prod.fst
  batch z := BridgeHybrid.group (S.P (batch i z)).toProjectors fun a => a.2.1

/-- Extract right line and batch measurements from the exposed replies (sec:prices). -/
def fromR : Instruments F κ where
  line w := BridgeHybrid.group (S.Q (line i w)).toProjectors Prod.fst
  batch z := BridgeHybrid.group (S.Q (batch i z)).toProjectors fun a => a.2.1

omit [Fintype L]
/-- An inconsistent point value costs at most the verifier's two-line rejection (sec:prices). -/
theorem point_le :
    e.geometry.rawP (e.fromL d S i) (e.fromR d S i) u ≤ (e.localTests i).pointCost S u := by
  simp only [Geometry.rawP,geometry,LocalTests.pointCost,E₂,localTests,together,
    Draw.map_E,Draw.bind_E,Draw.product_E]
  refine Draw.mono _ fun z => DrawCost.on_support _ fun w hw =>
    DrawCost.on_support _ fun v hv => ?_
  rw [fromL,fromR]
  dsimp only
  rw [event_group]
  refine BridgeHybrid.event_mono _ _ _ fun a b ha => ?_
  change (!e.verify (line i w) (line i v) a b) = true
  cases h : e.verify (line i w) (line i v) a b
  · rfl
  · exact False.elim ((of_decide_eq_true ha) (e.compare_line hw hv h))

/-- A failing slot forces rejection of the actual line and batch comparison in both orders
(sec:prices). -/
lemma batch_pair (z : Batch F) (j : Fin 12) (w : Line F)
    (hw : (e.lines (e.atSlot z j)).w w ≠ 0) :
    event u ((e.fromL d S i).line w) ((e.fromR d S i).batch z) (e.geometry.bad z j) ≤
      rejectAt S u (line i w) (batch i z) ∧
    event u ((e.fromL d S i).batch z) ((e.fromR d S i).line w)
      (fun a b => e.geometry.bad z j b a) ≤ rejectAt S u (batch i z) (line i w) := by
  simp only [fromL,fromR,event_group,Geometry.bad,geometry]
  constructor
  · refine BridgeHybrid.event_mono _ _ _ fun a b ha => ?_
    change (!e.verify (line i w) (batch i z) a b) = true
    cases h : e.verify (line i w) (batch i z) a b
    · rfl
    · exact False.elim ((of_decide_eq_true ha) (e.compare_batch hw h))
  · refine BridgeHybrid.event_mono _ _ _ fun a b ha => ?_
    change (!e.verify (batch i z) (line i w) a b) = true
    cases h : e.verify (batch i z) (line i w) a b
    · rfl
    · exact False.elim ((of_decide_eq_true ha) (e.compare_batch hw (e.swap h)))

/-- Pay raw line and batch mismatch from the oriented J test (sec:prices). -/
theorem batch_le :
    e.geometry.rawJ (e.fromL d S i) (e.fromR d S i) u ≤
    E₂ (fair (e.localTests i).J) (rejectAt S u) := by
  unfold Geometry.rawJ
  simp only [E₂,fair_E,localTests,packed,Draw.map_E,Draw.bind_E]
  simp only [div_eq_mul_inv,← Draw.scale',← Draw.add]
  refine Draw.mono _ fun z => DrawCost.on_support _ fun w hw =>
    mul_le_mul_of_nonneg_right ?_ (by norm_num)
  exact (e.batch_pair d S i u z.1 z.2 w hw).elim add_le_add

end Protocol
end Wire
#print axioms Wire.Protocol.point_le
#print axioms Wire.Protocol.batch_pair
#print axioms Wire.Protocol.batch_le
end MIPStar.GapFormal.ScalePrice
