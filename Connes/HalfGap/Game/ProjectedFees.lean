import Connes.HalfGap.Base
import Connes.HalfGap.Game.Abstention
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Compared
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Corner
import Connes.HalfGap.Game.Covered
import Connes.HalfGap.Game.Crossing
import Connes.HalfGap.Game.Exclusive
import Connes.HalfGap.Game.Factors
import Connes.HalfGap.Game.Fees0
import Connes.HalfGap.Game.Fees1
import Connes.HalfGap.Game.Gate
import Connes.HalfGap.Game.GrovePlayer
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.IndexedLaw
import Connes.HalfGap.Game.LinePayment
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.LogCosts
import Connes.HalfGap.Game.LoomSite
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.PairedLine
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Prices
import Connes.HalfGap.Game.Radius0
import Connes.HalfGap.Game.Radius1
import Connes.HalfGap.Game.Rate0
import Connes.HalfGap.Game.Rate1
import Connes.HalfGap.Game.Reinsert
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Six
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Surcharge
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.Tariff
import Connes.HalfGap.Game.TestCloud
import Connes.HalfGap.Game.TestImage
import Connes.HalfGap.Game.Together
import Connes.HalfGap.Game.Transfer
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Identify the terminal measurement and decoder masses on the enlarged spaces. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
local notation "N₂" => Connes.Dinur.BridgeJoin.sq
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open Connes.Dinur Connes.Dinur.BridgePath ScalePrice.Enlarge
variable (l₁ : Dilation L ι ι) (l₂ : Dilation L κ κ)
  (i : Addr W) (a : Pair (Addr W)) (C : ι × κ → ℂ)
local notation "baseR" => Classical.arbitrary (Reply F)
local notation "T₁" => bigger l₁ l₂ baseR S
local notation "liftV" => ScalePrice.Enlarge.vec l₁ l₂
open Settlement
variable {l₁ l₂}
  {M : Addr W → POVM L ι} {N : Addr W → POVM L κ}
  {T : Addr W → Projectors L (Fin l₁.n)} {H : Addr W → Projectors L (Fin l₂.n)}
  (hp : ∀ i, Pull l₁ (M i) (T i)) (hN : ∀ i, Pull l₂ (N i) (H i))
include hp hN

omit [Fintype W] [Nonempty W] [DecidableEq F] in
lemma blank_grow : blank T H b i (liftV C) = fail (M i) (N i) b.ok C :=
  fail_eq b.ok C (hp i) (hN i)

lemma single_grow : singles T₁ T H b i =
    Padding.soloCost (M i) (N i) b.ok (lineMid S i) := by
  rw [singles,line_grow,HalfGap.Report.alone]
  have e := Padding.soloCost_eq b.ok (lineMid S i) (hp i) (hN i)
  rw [marked_failure T b i,marked_failure H b i,sub_sub_cancel,sub_sub_cancel] at e
  exact e

lemma last_grow :
    lastMiss T₁ T H b a = (lastL S b a (N (front a))+lastR S b a (M (front a)))/2 := by
  have el (z : Packet F) :
      (routeL T₁ H b a z).bad (Fin.last 16) =
        Padding.mass (N (front a)) (S.P (full a z)).toProjectors
          (ScalePrice.Decoder.reverse (S.u (full a z))) (endpoint b a z) :=
    Padding.left (l:=l₁) baseR _ (hN _) _ _
  have er (z : Packet F) :
      (routeR T₁ T b a z).bad (Fin.last 16) =
        Padding.mass (M (front a)) (S.Q (full a z)).toProjectors
          (S.v (full a z)) (endpoint b a z) :=
    Padding.right (r:=l₂) baseR _ (hp _) _ _
  simp only [lastMiss,el,er,lastL,lastR,div_eq_mul_inv,Draw.scale',Draw.add]

lemma summary_grow (Z l : ℝ) :
    summary T₁ T H b a Z l = record S b a (M (front a)) (N (front a)) Z l := by
  simp only [summary,record,last_grow S b a hp hN,caught_grow,move_grow,
    lightU_grow,lightV_grow,fullStack_grow,line_grow,blank_grow b _ _ hp hN]
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Apply a comparison in every mode using a single measurement at its front address. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
local notation "N₂" => Connes.Dinur.BridgeJoin.sq
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open Connes.Dinur Connes.Dinur.BridgePath ScalePrice.Enlarge
variable (l₁ : Dilation L ι ι) (l₂ : Dilation L κ κ)
  (i : Addr W) (a : Pair (Addr W)) (C : ι × κ → ℂ)
local notation "baseR" => Classical.arbitrary (Reply F)
local notation "T₁" => bigger l₁ l₂ baseR S
local notation "liftV" => ScalePrice.Enlarge.vec l₁ l₂
open Settlement
variable {l₁ l₂}
  {M : Addr W → POVM L ι} {N : Addr W → POVM L κ}
  {T : Addr W → Projectors L (Fin l₁.n)} {H : Addr W → Projectors L (Fin l₂.n)}
  (hp : ∀ i, Pull l₁ (M i) (T i)) (hN : ∀ i, Pull l₂ (N i) (H i))
include hp hN
variable {S b} {w : Addr W → ℝ}
  (recover : ∀ i, Recovery S b i (M i) (N i) (w i))
include recover

theorem decoded (i : Addr W) (C : ι × κ → ℂ) :
    Decoded T₁ T H b i (liftV C) (w i) := by
  refine ⟨?_,?_,?_⟩
  · rw [blank_grow b _ _ hp hN,joint_grow]
    exact (recover i).mixed C
  · rw [single_grow S b i hp hN]
    exact (recover i).alone
  · rw [threshold,line_grow,blank_grow b _ _ hp hN,primary_grow]
    exact (recover i).sharp
variable {f : Settlement.Form}

theorem discharged (h : Neutral S e.silent e.silent) (v : r.Valid d n price)
    (a : f.Valid d n r) (β : 0 < d.β)
    (t : ∀ i, Pool.Valid (e.localTests i)) (C : Addr W → ι × κ → ℂ)
    (s : ∀ i, Selected S i d n r f.G (C i)) :
    Pays T₁ T H b d n (fun i => liftV (C i)) := by
  apply all_paid
  intro j
  obtain ⟨Z,k⟩ := (recover (front j)).claim j rfl
  refine charge_last a v β (t _) (guard_grow S l₁ l₂ j h v)
    (selected_grow S l₁ l₂ _ _ (s _)) (decoded hp hN recover _ _) (M:=Z) ?_
  rw [summary_grow S b j hp hN]
  exact k
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! A decoder supply on the original spaces proves the entire unnormalized estimate. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
local notation "N₂" => Connes.Dinur.BridgeJoin.sq
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open Connes.Dinur Connes.Dinur.BridgePath ScalePrice.Enlarge
variable (l₁ : Dilation L ι ι) (l₂ : Dilation L κ κ)
  (i : Addr W) (a : Pair (Addr W)) (C : ι × κ → ℂ)
local notation "baseR" => Classical.arbitrary (Reply F)
local notation "T₁" => bigger l₁ l₂ baseR S
local notation "liftV" => ScalePrice.Enlarge.vec l₁ l₂
open Settlement
local notation "ξ" => Menu.center S

def accounted (n : Invoice) := n.gap*(N₂ ξ+Menu.spread S) ≤ totalPay S n

lemma shrink (n : Invoice) (h : accounted T₁ n) : accounted S n := by
  simp only [accounted,Menu.spread,Menu.center,Padding.center,Padding.variation,len,
    address_grow] at h
  exact h

lemma before (n : Invoice) (h : accounted (revise S e.silent e.silent) n) :
    accounted S n := by
  have u (k : ℝ) : paid (revise S e.silent e.silent) k = paid S k := by
    funext z
    rw [paid,paid,localBill,localBill,unchanged]
    rfl
  simp only [accounted,totalPay,addressPay,u] at h
  exact h
variable [Nonempty L] {f : Settlement.Form}

structure Calibrated (price : J → Penalty) (d : HalfGap.Column) (n : Invoice)
    (r : Exterior.Rates) (f : Settlement.Form) : Prop where
  general : d.Valid price n
  guard : r.Valid d n price
  cycle : f.Valid d n r
variable {S b} (cal : Calibrated price d n r f)
  (size : Fintype.card F = 2^18) (good : Boundary.Good e.π)
  (list : HS.Collision (Draw.uniform Index) e.hash χ) (test : Scored b)
  (t : ∀ i, Pool.Valid (e.localTests i))
include cal size good list test t

theorem Supplies.pays (sp : Supplies S b) (h : Neutral S e.silent e.silent)
    (s : Signal.Separate S) : accounted S n := by
  choose C hc using fun i =>
    choose_mixed i cal.guard h (t i) cal.general.cross.toBasics cal.cycle.near
  choose M N w hw using sp
  obtain ⟨l⟩ := BridgePVM.dilation L ι ι
  obtain ⟨m⟩ := BridgePVM.dilation L κ κ
  choose T hp using fun i => ScalePrice.Enlarge.realize l (M i)
  choose H hN using fun i => ScalePrice.Enlarge.realize m (N i)
  have u := discharged hp hN hw h cal.guard cal.cycle cal.general.beta t C hc
  apply shrink S l m
  exact summed _ T H b d n _ cal.general (prices l m baseR S s)
    size good list test (fun i => (selected_grow S l m _ _ (hc i)).displaced) u

theorem settle (sp : Supplies (revise S e.silent e.silent) b) (s : Signal.Separate S) :
    accounted S n :=
  before S n (Supplies.pays cal size good list test t sp (revised S e.silent e.silent) s)

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Both direct estimates from the decoder, using the stated physical field. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Connes.Dinur Connes.Dinur.HalfGapRun Wire Wire.Protocol SumTest Codes
open Signal Image Exterior Prices
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 2500
set_option synthInstance.maxSize 4096
variable {W L F : Type} [Fintype W] [Nonempty W] [Fintype L] [Nonempty L]
  [Field F] [Fintype F] [DecidableEq F] {e : Protocol (Addr W) F} {b : e.Ledger L}

/-- A simultaneous, original-space decoder for each exposure. -/
def Equipped (b : e.Ledger L) : Prop :=
  ∀ {q : Schedule} {hq : 0 ≤ q} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (S : Exposure (e.menu.game e.verify q hq) book ι κ), Supplies S b

theorem measure_row {d : HalfGap.Column} {n : Invoice} {r : Exterior.Rates}
    {f : Settlement.Form} (cal : Calibrated book d n r f)
    (size : Fintype.card F = 2^18) (good : Boundary.Good e.π)
    (list : HS.Collision (Draw.uniform Index) e.hash χ) (test : Scored b)
    (t : ∀ i, Pool.Valid (e.localTests i)) (recov : Equipped b)
    {w : Sieve.Pattern} {k : ℝ} {u : Transfer.Rates} {p : Transfer.Price}
    (hn : 0 ≤ rate w) (hk : p.h = p.t*k)
    (eq : invoice u p (rate w) k (fee w) = n) :
    e.menu.Estimate e.verify hn book u p := by
  intro ι κ _ _ _ _ S h
  have a := settle cal size good list test t (recov (revise S e.silent e.silent)) h
  have hf : fee w .common = 1 := by rw [fees]; norm_num [Sieve.den]
  rw [accounted,← eq,account S hk hf] at a
  exact a

theorem both_rows (size : Fintype.card F = 2^18) (good : Boundary.Good e.π)
    (list : HS.Collision (Draw.uniform Index) e.hash χ) (test : Scored b)
    (t : ∀ i, Pool.Valid (e.localTests i)) (recov : Equipped b) :
    Measured e := by
  refine ⟨Fin 12,inferInstance,book,?_,?_⟩
  · have h : Calibrated book col0 units0 fees0 form0 :=
      ⟨valid0,fees_valid0,form_valid0⟩
    exact measure_row h size good list test t recov Menu.strong0.nn (by norm_num [a0]) align0
  · have h : Calibrated book col1 units1 fees1 form1 :=
      ⟨valid1,fees_valid1,form_valid1⟩
    exact measure_row h size good list test t recov Menu.strong1.nn (by norm_num [a1]) align1
variable [CharP F 2] (size : Fintype.card F = 2^18) (B : BatchKit F)

def Prepared : Prop :=
  ∀ {E : Fin 14 ↪ F} {s : Fin 17 ↪ F} {D : Sites E s} {T U : Type}
    [Fintype T] [Nonempty T] [Fintype U] (L : Link D T U),
      Equipped (L.ledger (B.supplies size) size)

theorem quote_ready (recov : Prepared size B) : Quoted size B := by
  intro E s D T U _ _ _ L rare screen
  let b := B.supplies size
  exact both_rows size b.good b.collision (L.scored b size rare screen)
    (Curve.pool B.slots B.law (chart s) (L.plan b) size rfl rfl rfl) (recov L)

end MIPStar.GapFormal.HalfGap
end

/-! The point sampler and three inputs to original-space recovery. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
local notation "N₂" => Connes.Dinur.BridgeJoin.sq
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open HalfGap.Grove
variable {A : Type} [Fintype A] {c : Curve.Chart F}
  (a : e.Ledger (Option A)) (i : Addr W)

def shape (e : Protocol (Addr W) F) : Geometry F := ⟨e.lines,atLine e⟩

def lineP : Instruments F ι := ⟨fun w => (S.P (line i w)).toProjectors⟩

def lineQ : Instruments F κ := ⟨fun w => (S.Q (line i w)).toProjectors⟩
local notation "D" => e.shape
local notation "M₁" => lineP S i
local notation "M₂" => lineQ S i
local notation "S₁" => scan D (M₁)
local notation "S₂" => scan D (M₂)
local notation "f₀" => fun u => a.reading (some u)
local notation "mid" => lineMid S i

section
variable {δ θ : Type} [Fintype δ] [DecidableEq δ] [Fintype θ] [DecidableEq θ]

omit [DecidableEq F] in
lemma average_pair (p : Scan F δ) (q : Scan F θ) (U : δ × θ → ℂ) (x : Point F) (a : F) :
    pair U ((p.M x).E a) ((q.M x).E a) = (p.lines x).E fun w => (q.lines x).E fun t =>
    pair U ((p.P x w).E a) ((q.P x t).E a) := by
  unfold Scan.M ScalePrice.Leakage.avg
  simp only [pair_mix_l]
  simp only [pair_mix_r,Draw.E]
end

theorem raw_primary (v : ι × κ → ℂ) :
    (D).rawP (M₁) (M₂) v = primaryLoss S i v := by
  rw [Geometry.rawP,primaryLoss,onP]
  apply Draw.cong
  intro z
  simp only [average_pair,← Draw.sum]
  change N₂ v - (e.lines z).E (fun w => (e.lines z).E (fun t =>
    ∑ a, pair v (((S₁).P z w).E a) (((S₂).P z t).E a))) = _
  rw [← (e.lines z).const (N₂ v),← Draw.sub]
  refine Draw.cong _ fun w => ?_
  rw [← (e.lines z).const (N₂ v),← Draw.sub]
  refine Draw.cong _ fun t => ?_
  rw [pMiss,outputMiss,losing_eq]
  exact ScalePrice.Channel.mismatch v ((M₁).line w) ((M₂).line t) (atLine e z) (atLine e z)
variable (m : Player (scan e.shape (lineP S i)) (fun u => a.reading (some u)))
  (o : Player (scan e.shape (lineQ S i)) (fun u => a.reading (some u)))

/-- The residual mass estimate on arbitrary vectors. -/
def Affordable := ∀ v, fail₂ v m o ≤ mixedLoss S i v

/-- The hidden comparison at the last boundary. -/
def Compared := ∀ j, front j = i → ∃ z,
  (record S a j m.measurement o.measurement z (err₂ (mid) m o)).Good

theorem supply [CharP F 2] (size : Fintype.card F = 2^18)
    (ok : a.ok = Option.isSome) (good : Design c D (f₀))
    (pay : ∀ j (m : Player (scan D (lineP S j)) (f₀))
      (o : Player (scan D (lineQ S j)) (f₀)), Affordable S a j m o)
    (comp : ∀ j (m : Player (scan D (lineP S j)) (f₀))
      (o : Player (scan D (lineQ S j)) (f₀)), Compared S a j m o) :
    Supplies S a := by
  intro j
  obtain ⟨u⟩ := exists_player (scan D (lineP S j)) (f₀)
  obtain ⟨v⟩ := exists_player (scan D (lineQ S j)) (f₀)
  refine ⟨u.measurement,v.measurement,err₂ (lineMid S j) u v,?_,?_,?_,comp j u v⟩
  · intro C
    rw [ok,actual_fail]
    exact pay j u v C
  · rw [ok]
    exact Grove.alone u v _
  · rw [ok,actual_fail]
    have h := Grove.cutoff (lineMid S j) good (lineP S j) (lineQ S j) u v size
    rw [raw_primary] at h
    exact h

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Reversal of projections, conditional disagreement and the two common centers. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
local notation "N₂" => Connes.Dinur.BridgeJoin.sq
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open HalfGap.Grove ScalePrice.Decoder HalfGap.Paired
open Connes.Dinur.BridgeWalsh
open ScalePrice.Grove (flip_pair)
variable {A : Type} [Fintype A] {c : Curve.Chart F}
  (a : e.Ledger (Option A)) (j : Pair (Addr W))
local notation "D" => e.shape
local notation "pos₀" => front j
local notation "x₀" => line (pos₀)
local notation "M₁" => lineP S (pos₀)
local notation "M₂" => lineQ S (pos₀)
local notation "S₁" => scan D (M₁)
local notation "S₂" => scan D (M₂)
local notation "m₀" => lineMid S (pos₀)
local notation "Lns" => Draw.uniform (Line F)
local notation "U₁" => (fun w => S.u (x₀ w))
local notation "V₁" => (fun w => S.v (x₀ w))
local notation "U₂" => (fun w => reverse (S.u (x₀ w)))
local notation "V₂" => (fun w => reverse (S.v (x₀ w)))
variable (m : Player (scan e.shape (lineP S (front j))) (fun u => a.reading (some u)))
  (o : Player (scan e.shape (lineQ S (front j))) (fun u => a.reading (some u)))

omit [DecidableEq ι] [DecidableEq κ] in
lemma reverse_sum {H : Type} [Fintype H] (v : H → ι × κ → ℂ) :
    reverse (∑ i, v i) = ∑ i, reverse (v i) := by
  funext t
  simp only [reverse,Finset.sum_apply]

lemma reverse_lose {H K : Type} [Fintype H] [Fintype K]
    (P : Lens H ι) (Q : Lens K κ) (f : H → K → Bool) (u : ι × κ → ℂ) :
    losing Q P (fun a b => f b a) *ᵥ reverse u = reverse (losing P Q f *ᵥ u) := by
  simp only [losing,Connes.Dinur.BridgeWalsh.select,Fintype.sum_prod_type,sum_mulVec,
    reverse_sum,Connes.Dinur.BridgeWalsh.product]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  split
  · exact tensor_symm _ _ _
  · simp [reverse]; rfl

lemma reverse_dist (z : Point F) (w v : Line F) :
    comparison (e:=D) (M₂) (M₁) (V₂ w) z w v (U₂ v) =
    comparison (e:=D) (M₁) (M₂) (U₁ v) z v w (V₁ w) := by
  unfold comparison
  refine sum_congr rfl fun u _ => ?_
  let X := (((S₁).P z v).E u)
  let Y := (((S₂).P z w).E u)
  change N₂ ((Y ⊗ₖ 1) *ᵥ (V₂ w) - (1 ⊗ₖ X) *ᵥ (U₂ v)) =
    N₂ ((X ⊗ₖ 1) *ᵥ (U₁ v) - (1 ⊗ₖ Y) *ᵥ (V₁ w))
  rw [tensor_symm,tensor_symm,ScalePrice.Stack.flip_sub]
  exact reversed ((X ⊗ₖ 1) *ᵥ (U₁ v) - (1 ⊗ₖ Y) *ᵥ (V₁ w))

lemma reverse_primary :
    costP (e:=D) (M₂) (M₁) (V₂) (U₂) = costP (e:=D) (M₁) (M₂) (U₁) (V₁) := by
  unfold costP
  refine Draw.cong _ fun z => ?_
  rw [Draw.flip]
  exact Draw.cong _ fun v => Draw.cong _ fun w => reverse_dist S j z w v

lemma cost_primary :
    costP (e:=D) (M₁) (M₂) (U₁) (V₁)/2 = fullStack S (pos₀) := by
  simp only [costP,fullStack,onP,ScalePrice.Stack.dual,ScalePrice.Stack.dist,
    ScalePrice.Stack.readL_S,ScalePrice.Stack.readR_S,Matrix.mul_one,Matrix.one_mul,
    div_eq_mul_inv,Draw.scale']
  rfl

omit [DecidableEq F] in
lemma left_spread (h : e.lines = Curve.through c) :
    (Lns).spread (U₁) (m₀) = lightU S (pos₀) := by
  rw [lightU,Draw.spread,Draw.spread,localTests,Draw.map_E,usual,h,Curve.marginal]

omit [DecidableEq F] in
lemma right_spread (h : e.lines = Curve.through c) :
    (Lns).spread (V₁) (m₀) = lightV S (pos₀) := by
  rw [lightV,Draw.spread,Draw.spread,localTests,Draw.map_E,usual,h,Curve.marginal]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq F] in
lemma turn_spread (f : Line F → ι × κ → ℂ) (u : ι × κ → ℂ) :
    (Lns).spread (fun w => reverse (f w)) (reverse u) = (Lns).spread f u :=
  Draw.cong _ fun w => reversed (f w-u)

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! The two orientations use the same selector law and opposite full images. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
local notation "N₂" => Connes.Dinur.BridgeJoin.sq
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open HalfGap.Grove ScalePrice.Decoder HalfGap.Paired
open Connes.Dinur.BridgeWalsh
open ScalePrice.Grove (flip_pair)
variable {A : Type} [Fintype A] {c : Curve.Chart F}
  (a : e.Ledger (Option A)) (j : Pair (Addr W))
local notation "D" => e.shape
local notation "pos₀" => front j
local notation "x₀" => line (pos₀)
local notation "M₁" => lineP S (pos₀)
local notation "M₂" => lineQ S (pos₀)
local notation "f₀" => fun u => a.reading (some u)
local notation "m₀" => lineMid S (pos₀)
local notation "P₁" => (fun w => S.P (x₀ w))
local notation "Q₁" => (fun w => S.Q (x₀ w))
local notation "fullR" => (fun z => S.Q (full j z))
local notation "fullL" => (fun z => S.P (full j z))
local notation "U₁" => (fun w => S.u (x₀ w))
local notation "V₁" => (fun w => S.v (x₀ w))
local notation "U₂" => (fun w => reverse (S.u (x₀ w)))
local notation "V₂" => (fun w => reverse (S.v (x₀ w)))
local notation "W₁" => (fun z => S.v (full j z))
local notation "W₂" => (fun z => reverse (S.u (full j z)))
variable (m : Player (scan e.shape (lineP S (front j))) (fun u => a.reading (some u)))
  (o : Player (scan e.shape (lineQ S (front j))) (fun u => a.reading (some u)))

def rightSide := docket (P₁) (fullR) (M₂) m (U₁) (V₁) (W₁) (m₀) (endpoint a j)

def leftSide := docket (Q₁) (fullL) (M₁) o (V₂) (U₂) (W₂) (reverse (m₀)) (endpoint a j)
open Settlement
local notation "R₀" => rightSide S a j m
local notation "L₀" => leftSide S a j o

lemma end_detect (h : a.ok = Option.isSome) :
    Detected (f₀) (endpoint a j) := by
  constructor
  · intro z y
    simp [endpoint,HS.fails,h]
  intro z y g b
  simp only [endpoint,HS.fails,h,Option.isSome_some,Bool.true_and,decide_eq_true_eq] at b
  exact (Draw.cong _ fun t => by congr).trans_le (a.hidden j z (some g) y b)

lemma right_observed : (R₀).caught = caughtR S j := by
  simp only [rightSide,docket,Firth.entries,Firth.together,marks,Draw.product_E]
  rfl

lemma left_observed : (L₀).caught = caughtL S j := by
  simp only [leftSide,docket,Firth.entries,Firth.together,marks,Draw.product_E]
  refine Draw.cong _ fun z => Draw.cong _ fun t => Draw.cong _ fun w => ?_
  have e₁ : losing (S.Q (x₀ w)) (S.P (full j z))
      (fun b u => decide (atLine e (pointAt z.1 t) b ≠ point t u)) *ᵥ (V₂ w) =
      reverse (aBack S j z t w *ᵥ (V₁ w)) := by
    have hs : (fun b u => decide (atLine e (pointAt z.1 t) b ≠ point t u)) =
        fun b u => decide (point t u ≠ atLine e (pointAt z.1 t) b) := by
      funext b u
      exact decide_eq_decide.mpr ne_comm
    rw [hs]
    exact reverse_lose (S.P (full j z)) (S.Q (x₀ w))
      (fun u b => decide (point t u ≠ atLine e (pointAt z.1 t) b)) (V₁ w)
  change N₂ ((1 ⊗ₖ (S.P (full j z)).cut) *ᵥ (losing (S.Q (x₀ w)) (S.P (full j z))
    (fun b u => decide (atLine e (pointAt z.1 t) b ≠ point t u)) *ᵥ (V₂ w))) = _
  rw [e₁,tensor_symm,reversed]
  rfl

lemma right_motion : (R₀).moved = moveR S j := by
  simp only [rightSide,docket,Firth.entries,Firth.together,marks,Draw.product_E]
  refine Draw.cong _ fun z => Draw.cong _ fun t => Draw.cong _ fun w => ?_
  change N₂ (cutR S j z *ᵥ (W₁ z-U₁ w)) = N₂ (cutR S j z *ᵥ (U₁ w-W₁ z))
  rw [Matrix.mulVec_sub,Matrix.mulVec_sub,ScalePrice.Stack.flip_sub]

lemma left_motion : (L₀).moved = moveL S j := by
  simp only [leftSide,docket,Firth.entries,Firth.together,marks,Draw.product_E]
  refine Draw.cong _ fun z => Draw.cong _ fun t => Draw.cong _ fun w => ?_
  change N₂ ((1 ⊗ₖ (S.P (full j z)).cut) *ᵥ reverse (S.u (full j z)-V₁ w)) =
    N₂ (cutL S j z *ᵥ (V₁ w-S.u (full j z)))
  rw [tensor_symm,reversed,cutL,Matrix.mulVec_sub,Matrix.mulVec_sub,
    ScalePrice.Stack.flip_sub]

lemma right_variance (h : Design c D (f₀)) : (R₀).variance = lightU S (pos₀) :=
  (variance_docket h _ _ _ _ _ _ _ _ _).trans (left_spread S j h.lines)

lemma left_variance (h : Design c D (f₀)) : (L₀).variance = lightV S (pos₀) :=
  (variance_docket h _ _ _ _ _ _ _ _ _).trans
    ((turn_spread (V₁) (m₀)).trans (right_spread S j h.lines))

lemma right_spread_eq (h : Design c D (f₀)) : (R₀).spread = lightV S (pos₀) :=
  right_spread S j h.lines

lemma left_spread_eq (h : Design c D (f₀)) : (L₀).spread = lightU S (pos₀) :=
  (turn_spread (U₁) (m₀)).trans (left_spread S j h.lines)

lemma right_primary : (R₀).primary = fullStack S (pos₀) := cost_primary S j

lemma left_primary : (L₀).primary = fullStack S (pos₀) :=
  (congrArg (·/2) (reverse_primary S j)).trans (cost_primary S j)

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end
