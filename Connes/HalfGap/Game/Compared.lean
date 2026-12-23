import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Covered
import Connes.HalfGap.Game.Crossing
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Reinsert
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Support
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.Tariff
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Hidden comparisons, using the same default line report in every direction. -/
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
local notation "Pts" => Draw.uniform (Point F)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}

def silent (e : Protocol (Addr W) F) : Prompt (Addr W) F → Reply F
  | .inr (.inl (_,u)) =>
    (0,(fun s => e.compress u s (e.scalar (e.atSlot u s) 0)),Classical.arbitrary _)
  | _ => (0,Classical.arbitrary _)

def atLine (e : Protocol (Addr W) F) (z : Point F) (a : Reply F) := e.scalar z a.1

def atHash (e : Protocol (Addr W) F) (u : Batch F) (s : Fin 12) (a : Reply F) :=
  e.compress u s (atLine e (e.atSlot u s) a)

def atBatch (s : Fin 12) (a : Reply F) := a.2.1 s

def pMiss (i : Addr W) (z : Point F) (w v : Line F) :=
  outputMiss S (line i w) (line i v) (atLine e z) (atLine e z)

def jMiss (i : Addr W) (u : Batch F) (s : Fin 12) (w : Line F) :=
  outputMiss S (line i w) (batch i u) (atHash e u s) (atBatch s)

def jBack (i : Addr W) (u : Batch F) (s : Fin 12) (w : Line F) :=
  outputMiss S (batch i u) (line i w) (atBatch s) (atHash e u s)

def aMiss (i : Pair (Addr W)) (z : Packet F) (t : F) (w : Line F) :=
  outputMiss S (line (front i) w) (full i z) (atLine e (pointAt z.1 t)) (point t)

def aBack (i : Pair (Addr W)) (z : Packet F) (t : F) (w : Line F) :=
  outputMiss S (full i z) (line (front i) w) (point t) (atLine e (pointAt z.1 t))

omit [Fintype W] [Nonempty W] [DecidableEq F] in
lemma reverse_check {x y u v} (h : e.verify x y u v = true) : e.verify y x v u = true :=
  decide_eq_true (And.symm (of_decide_eq_true h))
variable {S} (g : Neutral S e.silent e.silent)
include g

lemma p_checks (i : Addr W) (z : Point F) {w v : Line F}
    (hw : (e.lines z).w w ≠ 0) (hv : (e.lines z).w v ≠ 0) :
    Checks S (line i w) (line i v) (pMiss S i z w v) true :=
  g.check _ _ _ _ true (fun _ => rfl) (fun _ _ => e.compare_line hw hv)

lemma j_checks (i : Addr W) (u : Batch F) (s : Fin 12) {w : Line F}
    (hw : (e.lines (e.atSlot u s)).w w ≠ 0) :
    Checks S (line i w) (batch i u) (jMiss S i u s w) true ∧
    Checks S (batch i u) (line i w) (jBack S i u s w) true :=
  ⟨g.check _ _ _ _ true (fun _ => rfl) (fun _ _ => e.compare_batch hw),
    g.check _ _ _ _ true (fun _ => rfl)
      (fun _ _ h => (e.compare_batch hw (reverse_check h)).symm)⟩

lemma a_checks (i : Pair (Addr W)) (z : Packet F) (t : F) {w : Line F}
    (hw : (e.lines (pointAt z.1 t)).w w ≠ 0) :
    Checks S (line (front i) w) (full i z) (aMiss S i z t w) false ∧
    Checks S (full i z) (line (front i) w) (aBack S i z t w) false :=
  ⟨g.check _ _ _ _ false (by simp) (fun _ _ => e.compare_full hw),
    g.check _ _ _ _ false (by simp)
      (fun _ _ h => (e.compare_full hw (reverse_check h)).symm)⟩
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Local P, J, and I bills and comparisons on their exact sampling spaces. -/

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
local notation "Pts" => Draw.uniform (Point F)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open ScalePrice.DrawCost
variable (i : Addr W) (C : ι × κ → ℂ)

def onP (e : Protocol (Addr W) F) (f : Point F → Line F → Line F → ℝ) :=
  (Pts).E fun z => (e.lines z).E fun w => (e.lines z).E fun v => f z w v

def onJ (e : Protocol (Addr W) F) (f : Batch F → Fin 12 → Line F → ℝ) :=
  e.batches.E fun u => (Draw.uniform (Fin 12)).E fun s =>
    (e.lines (e.atSlot u s)).E fun w => f u s w

def primaryLoss := e.onP fun z w v => N₂ (pMiss S i z w v *ᵥ C)

def stackFee (r : Exterior.Rates) :=
  e.onP fun z w v => depth S (line i w) (line i v) (pMiss S i z w v) r

def jointLoss := e.onJ fun u s w =>
  (N₂ (jMiss S i u s w *ᵥ C)+N₂ (jBack S i u s w *ᵥ C))/2

def paidP (k : ℝ) := (e.localTests i).P.E (paid S k)

def paidJ (k : ℝ) := (fair (e.localTests i).J).E (paid S k)

def paidI := (e.localTests i).I.E (fun z => S.D z.1 z.2)

def allowance (r : Exterior.Rates) (n : Invoice) :=
  r.TD*(HalfGap.W.wp*paidP S i n.k+HalfGap.W.wj*paidJ S i n.k+HalfGap.W.wi*paidI S i)

def mixedLoss := HalfGap.W.wp*primaryLoss S i C+HalfGap.W.wj*jointLoss S i C

omit [Nonempty W] [DecidableEq F] in
lemma primary_E' (f : Prompt (Addr W) F × Prompt (Addr W) F → ℝ) :
    (e.localTests i).P.E f = e.onP fun _ w v => f (line i w,line i v) := by
  simp only [localTests,together,onP,Draw.map_E,Draw.bind_E,Draw.product_E]

lemma primary_swap (f : Prompt (Addr W) F × Prompt (Addr W) F → ℝ) :
    (e.localTests i).P.E (fun z => f z.swap) = (e.localTests i).P.E f := by
  rw [primary_E',primary_E']
  unfold onP
  exact Draw.cong _ fun _ => Draw.flip _ _ _

omit [Nonempty W] [DecidableEq F] in
lemma joint_E (f : Prompt (Addr W) F × Prompt (Addr W) F → ℝ) :
    (fair (e.localTests i).J).E f = e.onJ fun u _ w =>
      (f (line i w,batch i u)+f (batch i u,line i w))/2 := by
  simp only [fair_E,onJ,localTests,packed,Draw.map_E,Draw.bind_E,Draw.product_E,
    Prod.swap_prod_mk,div_eq_mul_inv,Draw.scale',Draw.add]

omit [DecidableEq F] in
lemma paidP_nn (h : 0 ≤ k) : 0 ≤ paidP S i k :=
  Draw.nn _ fun z => localBill_nn k S z.1 z.2 h

omit [DecidableEq F] in
lemma paidJ_nn (h : 0 ≤ k) : 0 ≤ paidJ S i k :=
  Draw.nn _ fun z => localBill_nn k S z.1 z.2 h

omit [DecidableEq F] in
lemma paidI_nn : 0 ≤ paidI S i :=
  Draw.nn _ fun z => S.nonneg z.1 z.2
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Local inequalities with signed excess preserved until the mixture is formed. -/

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
local notation "Pts" => Draw.uniform (Point F)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open ScalePrice.DrawCost
open HalfGap.W
variable {S} (i : Addr W) (C : ι × κ → ℂ)
  (g : Neutral S e.silent e.silent) (v : r.Valid d n price)
local notation "uD" => excess S r.D true C
local notation "uP" => excess S r.P false (lineMid S i)
include g v

theorem payP :
    primaryLoss S i C ≤ (e.localTests i).P.E uD+r.TD*paidP S i n.k := by
  have h := (Draw.uniform (Point F)).mono fun z =>
    on_support (e.lines z) fun w hw => on_support (e.lines z) fun k hk =>
      (p_checks g i z hw hk).simple v.mixed.shift.slope v.base v.alone C
  unfold primaryLoss paidP
  rw [primary_E',primary_E']
  simp only [onP,paid,Draw.add,Draw.scale] at h ⊢
  exact h

theorem payJ :
    jointLoss S i C ≤ (fair (e.localTests i).J).E uD+r.TD*paidJ S i n.k := by
  unfold jointLoss paidJ
  rw [joint_E,joint_E]
  have h := e.batches.mono fun u => (Draw.uniform (Fin 12)).mono fun s =>
    on_support (e.lines (e.atSlot u s)) fun w hw =>
      div_le_div_of_nonneg_right (add_le_add
        ((j_checks g i u s hw).1.simple v.mixed.shift.slope v.base v.alone C)
        ((j_checks g i u s hw).2.simple v.mixed.shift.slope v.base v.alone C))
        (by norm_num : (0:ℝ) ≤ 2)
  simp only [paid,onJ,div_eq_mul_inv,Draw.add,Draw.scale,Draw.scale'] at h ⊢
  linarith only [h]

omit g in
omit [DecidableEq F] in
theorem payI :
    0 ≤ (e.localTests i).I.E uD+r.TD*paidI S i := by
  have h := (e.localTests i).I.nn fun z =>
    Exterior.pilot S z.1 z.2 v.mixed.shift.slope v.base C
  rw [Draw.add,Draw.scale] at h
  exact h

theorem payBoth :
    d.cm*wp*primaryLoss S i C+r.cp*primaryLoss S i (lineMid S i)+r.cx*stackFee S i r ≤
    d.cm*wp*(e.localTests i).P.E uD+r.cp*(e.localTests i).P.E uP+r.T*paidP S i n.k := by
  have h := (Draw.uniform (Point F)).mono fun z =>
    on_support (e.lines z) fun w hw => on_support (e.lines z) fun k hk =>
      (p_checks g i z hw hk).paid v C (lineMid S i)
  unfold primaryLoss stackFee paidP
  rw [primary_E',primary_E',primary_E']
  simp only [onP,paid,Draw.add,Draw.scale] at h ⊢
  exact h

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Cancel the mixed excess only after summing the three formats. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
open W
variable {K : Type} {price : K → Penalty} {r : Rates} {d : HalfGap.Column} {n : Invoice}
  {P J I p j u l z : ℝ} (v : r.Valid d n price)
include v

omit v in
theorem Rates.Valid.mixed_pay
    (a : p ≤ u+r.TD*P) (b : j ≤ l+r.TD*J)
    (c : 0 ≤ z+r.TD*I) (k : wp*u+wj*l+wi*z ≤ 0) :
    wp*p+wj*j ≤ r.TD*(wp*P+wj*J+wi*I) := by
  obtain ⟨hp,hj,hi,_⟩ := mixWeights
  linarith only [mul_le_mul_of_nonneg_left a hp.le,mul_le_mul_of_nonneg_left b hj.le,
    mul_nonneg hi.le c,k]

theorem Rates.Valid.sum_pay {m b' w : ℝ}
    (hp : 0 ≤ P) (hj : 0 ≤ J) (hi : 0 ≤ I)
    (a : d.cm*wp*p+r.cp*m+r.cx*b' ≤ d.cm*wp*u+r.cp*w+r.T*P)
    (b : j ≤ l+r.TD*J) (c : 0 ≤ z+r.TD*I) (k : wp*u+wj*l+wi*z ≤ 0) (t : w ≤ 0) :
    d.cm*(wp*p+wj*j)+r.ce*(r.TD*(wp*P+wj*J+wi*I))+r.cp*m+r.cx*b' ≤
      n.p*P+n.j*J+n.i*I := by
  have h₁ := mul_le_mul_of_nonneg_left b (mul_nonneg v.cm mixWeights.2.1.le)
  have h₂ := mul_nonneg (mul_nonneg v.cm mixWeights.2.2.1.le) c
  have h₃ := mul_nonpos_of_nonneg_of_nonpos v.cm k
  have h₄ := mul_nonpos_of_nonneg_of_nonpos v.cp t
  linarith only [a,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right v.line hp,
    mul_le_mul_of_nonneg_right v.batch hj,mul_le_mul_of_nonneg_right v.pilot hi]
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Use the sharp separation rate to compare the line and mixed centers. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400
set_option synthInstance.maxSize 4096
variable {J : Type} {price : J → Penalty} {k T : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open ScalePrice (change_center midpoint_var keep_center LocalTests fair)
open HS.Fine (sep)
open W

namespace Pool
variable {X A : Type} [Fintype X] [Fintype A] [Nonempty X] {G : Game X X A A}
  (S : Exposure G price ι κ) {t : LocalTests X} {C : ι × κ → ℂ}

theorem line_motion (t : LocalTests X) (C : ι × κ → ℂ) :
    u*N₂ (t.line.center t.line S.u S.v-C) ≤
      (side t).variation (side t) S.u S.v C := by
  have e : (side t).variation (side t) S.u S.v C =
      u*t.line.variation t.line S.u S.v C+
      (1-u)*t.batch.variation t.batch S.u S.v C := by
    simp only [side,Draw.variation,Draw.spread,blend_E]
    ring
  rw [e,change_center S.u S.v t.line t.line C]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (t.line.variation_nn ..))
      mixWeights.2.2.2.1.le)
    (mul_nonneg (sub_nonneg.mpr mixWeights.2.2.2.2.1.le) (t.batch.variation_nn ..))

theorem close {M : ℝ} (hm : 0 ≤ M) (b : Basics price) (g : Valid t)
    (h : N₂ (C-(side t).center (side t) S.u S.v) ≤
      (M-1)*(side t).variation (side t) S.u S.v ((side t).center (side t) S.u S.v)) :
    (1-s₁)*2*(u*N₂ (t.line.center t.line S.u S.v-C)) ≤ M*(sep*E₂ (pairs t) S.D) := by
  have hc := (line_motion S t C).trans (keep_center S.u S.v (side t) (side t) h)
  have f := (midpoint_var S.u S.v g.mixed s₁_pos.le).trans
    ((pairs t).mono fun z => b.shift S z.1 z.2)
  rw [Draw.scale] at f
  unfold E₂
  have e : 0 ≤ (1-s₁)*2 := by norm_num [s₁]
  linarith only [mul_le_mul_of_nonneg_left hc e,mul_le_mul_of_nonneg_left f hm]

lemma total_pos : 0 < totalMix := add_pos (add_pos mixWeights.1 mixWeights.2.1)
  mixWeights.2.2.1
end Pool
end MIPStar.GapFormal.HalfGap
end

/-! A line midpoint is close to the chosen center under the joint price. -/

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
open HalfGap.W HS.Fine
variable (i : Addr W)

lemma allowance_ge (v : r.Valid d n price) :
    totalMix*E₂ (Pool.pairs (e.localTests i)) S.D ≤ allowance S i r n := by
  have p := paidP_nn S i v.kpos.le
  have j := paidJ_nn S i v.kpos.le
  have z := paidI_nn S i
  obtain ⟨hp,hj,hi,_⟩ := mixWeights
  unfold allowance
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) v.enough)
  unfold E₂
  rw [Pool.priced]
  have h (x : Prompt (Addr W) F × Prompt (Addr W) F) : S.D x.1 x.2 ≤ paid S n.k x :=
    le_add_of_nonneg_left (mul_nonneg v.kpos.le (event_nn ..))
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left (Draw.mono _ h) hp.le)
    (mul_le_mul_of_nonneg_left (Draw.mono _ h) hj.le)) _

lemma allowance_nn (v : r.Valid d n price) : 0 ≤ allowance S i r n :=
  (mul_nonneg Pool.total_pos.le ((Pool.pairs _).nn fun z => S.nonneg z.1 z.2)).trans
    (allowance_ge S i v)

def Near (M G : ℝ) : Prop := M*sep ≤ G^2*totalMix*((1-s₁)*2*u)

theorem nearby {C : ι × κ → ℂ} {G : ℝ}
    (v : r.Valid d n price) (b : Basics price) (t : Pool.Valid (e.localTests i))
    (f : Near d.M G) (m : N₂ (C-mixed S i) ≤ (d.M-1)*turbulence S i) :
    N₂ (lineMid S i-C) ≤ G^2*allowance S i r n := by
  have hm : 0 ≤ d.M := by linarith only [v.mixed.disp]
  have h := Pool.close S hm b t m
  unfold Near at f
  have g := mul_le_mul_of_nonneg_right f
    ((Pool.pairs (e.localTests i)).nn fun z => S.nonneg z.1 z.2)
  have hu := mixWeights.2.2.2.1
  have hs : 0 < 1-s₁ := by norm_num [s₁]
  have a := mul_le_mul_of_nonneg_left (allowance_ge S i v)
    (show 0 ≤ G^2*((1-s₁)*2*u) by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (1-s₁)*2*u by positivity)
  unfold E₂ at a h
  unfold lineMid
  linarith only [a,h,g]
end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Select one center with all three movement conclusions and the combined price. -/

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
open HalfGap.W
variable (i : Addr W)

def payment (n : Invoice) :=
  n.p*paidP S i n.k+n.j*paidJ S i n.k+n.i*paidI S i

def lastCost (d : HalfGap.Column) (n : Invoice) (r : Exterior.Rates) (C : ι × κ → ℂ) :=
  d.cm*mixedLoss S i C+r.ce*allowance S i r n+
    r.cp*primaryLoss S i (lineMid S i)+r.cx*stackFee S i r

structure Selected (d : HalfGap.Column) (n : Invoice) (r : Exterior.Rates)
    (G : ℝ) (C : ι × κ → ℂ) : Prop where
  displaced : N₂ (mixed S i-C) ≤ (d.M-1)*turbulence S i
  near : N₂ (lineMid S i-C) ≤ G^2*allowance S i r n
  loss : mixedLoss S i C ≤ allowance S i r n
  priced : lastCost S i d n r C ≤ payment S i n
variable {S} {G : ℝ} (v : r.Valid d n price) (g : Neutral S e.silent e.silent)
  (t : Pool.Valid (e.localTests i))

include t v in
omit [DecidableEq F] in
lemma mid_excess : (e.localTests i).P.E (excess S r.P false (lineMid S i)) ≤ 0 := by
  obtain ⟨m,a,b⟩ := v.lines.select S t.lines
  rw [zero_mul] at b
  change N₂ (m-lineMid S i) ≤ 0 at b
  have e : m = lineMid S i := sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp
    ((dot_sq _).trans (by
      rw [le_antisymm b (sq_nonnegative _)]; simp)))
  exact e ▸ a
include g v t

theorem choose_mixed (base : Basics price) (f : Near d.M G) :
    ∃ C, Selected S i d n r G C := by
  obtain ⟨C,k,h⟩ := v.mixed.select S t.mixed
  have w := mul_nonpos_of_nonneg_of_nonpos Pool.total_pos.le k
  rw [Pool.priced] at w
  have a := payP i C g v
  have b := payJ i C g v
  have c := payI (S:=S) i C v
  refine ⟨C,⟨(ScalePrice.Stack.flip_sub ..).trans_le h,nearby S i v base t f h,
    Exterior.Rates.Valid.mixed_pay (r:=r) a b c w,?_⟩⟩
  exact v.sum_pay (paidP_nn S i v.kpos.le) (paidJ_nn S i v.kpos.le) (paidI_nn S i)
    (payBoth i C g v) b c w (mid_excess (S:=S) i v t)

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! The spectral price for the two coefficients in the Firth comparison. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Settlement
open Signal Image Moving Connes.Dinur Real W
open Wire.Protocol
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500
variable {J : Type} {price : J → Penalty}
  {d : HalfGap.Column} {n : Invoice} {r : Exterior.Rates}

def h : ℝ := 13/262144

def cutoff : ℝ := 0.000106302595826625

def root := √(1/(2*(1-s₀)))

lemma survival : 0 < 1-h := by norm_num [h]

lemma gap : 0 < 1-s₀ := by norm_num [s₀]

lemma root_pos : 0 < root := by unfold root; have h := gap; positivity

lemma root_sq : root^2 = 1/(2*(1-s₀)) :=
  sq_sqrt (by have h := gap; positivity)

/-- Auxiliary prices, with rational upper bounds for the three square roots. -/
structure Form where
  G : ℝ
  γ : ℝ
  s : ℝ
  c : ℝ
  a : ℝ
  ν : ℝ
  R : ℝ
  u : ℝ
  weight : ℝ
  v : ℝ
  l : ℝ
  z : ℝ

namespace Form
variable (f : Form) (d : HalfGap.Column) (n : Invoice) (r : Exterior.Rates)

def g := f.s+f.γ

def t := f.R/r.a

def point := f.γ^2*f.c^2/(f.weight*f.u)

def mixed := f.γ^2*(1+f.G+f.a)^2/(f.v*f.u)

def head := f.t r+f.u+f.weight*f.u+f.v*f.u+f.l*f.g^2

structure Valid : Prop where
  near : Near d.M f.G
  Gpos : 0 ≤ f.G
  gamma : 0 ≤ f.γ
  gmin : h ≤ f.γ^2*(1-s₀)
  spos : 0 ≤ f.s
  smin : s₀ ≤ f.s^2
  cpos : 0 ≤ f.c
  cmin : 1+√h+√(2*s₀/(1-s₀)) ≤ (1-cutoff)*f.c
  apos : 0 ≤ f.a
  amin : cutoff*(1+f.G) ≤ (1-cutoff)*f.a
  nu : 0 < f.ν
  Rpos : 0 < f.R
  booked : r.A ≤ f.R*n.a
  upos : 0 < f.u
  lam : 0 < f.weight
  vpos : 0 < f.v
  lpos : 0 < f.l
  fixed : f.u = 2*f.l*r.b
  stack : r.cx = 2/(f.u*(1-s₀))
  quoteP : (1+f.ν)*d.alpha*f.c^2+f.point ≤ r.cp
  quoteD : (1+1/f.ν)*d.alpha*f.a^2+f.mixed ≤ r.ce
  lower : f.l ≤ f.z
  upper : f.head r ≤ f.z
  det : (f.l*f.g)^2 ≤ (f.z-f.head r)*(f.z-f.l)
  last : d.last*(f.R+f.z) ≤ 1-h
  positive : 0 ≤ d.last

end Form
end MIPStar.GapFormal.HalfGap.Settlement
end
