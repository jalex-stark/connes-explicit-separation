import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.CastSides
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.IndexedLaw
import Connes.HalfGap.Game.LinePayment
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Surcharge
import Connes.HalfGap.Game.TestImage
import Connes.HalfGap.Game.Unused
import Connes.HalfGap.Lemmas.LinearMatching

/-! One pair of physical prompts per comparison in a fixed classical branch. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)
set_option maxRecDepth 2400

def sectionCost (g : Observable F) (z : Context F) (i j : Form)
    (p : Mark) (x y : Mark) :=
  (U (Scene F)).E (see r e c d g z (i,x) (j,y) p.1 p.2)
variable (g : Observable F) (z : Context F)

lemma project (i j : Form) (u v : Bool → Branch → Mark) (m : Bool → Mark)
    (h : ∀ t, Models (u t) (v t) i j) :
    portion r e c d z g i j (coin.map m) =
      branch.E fun b => coin.E fun t => sectionCost r e c d g z i j (m t) (u t b) (v t b) := by
  simp only [portion,Draw.map_E]
  rw [Draw.flip (key i j),Draw.flip branch]
  exact Draw.cong _ fun t => (h t (fun x =>
    sectionCost r e c d g z i j (m t) x.1 x.2)).symm

lemma fix_pp :
    evaluate r e c d z g line line = portion r e c d z g line line lock := by
  simp only [evaluate,lock,portion,Draw.product_E,Draw.map_E]
  refine Draw.cong _ fun h => Draw.cong _ fun t => Eq.trans ?_ (Draw.const coin _)
  exact Draw.cong _ fun o => rfl

lemma fix_rare (i j : Form) (a : i = full ∨ i = pref) (b : j = full ∨ j = pref)
    (m : Bool → Mark) (h : ∀ f : Bool → ℝ, coin.E (fun t => f (m t).2) = coin.E f) :
    evaluate r e c d z g i j = portion r e c d z g i j (coin.map m) := by
  simp only [evaluate,portion,Draw.product_E,Draw.map_E]
  refine Draw.cong _ fun w => ?_
  let f := fun o => (U (Scene F)).E (see r e c d g z (i,w.1) (j,w.2) o o)
  have e' (t o : Bool) :
      (U (Scene F)).E (see r e c d g z (i,w.1) (j,w.2) t o) = f o := by
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rfl
  simp only [e',Draw.const,h f]

def P (b : Branch) (t : Bool) :=
  sectionCost r e c d g z line line (t,t) (left t b) (right t b)

def LA (b : Branch) (t : Bool) :=
  sectionCost r e c d g z line full (t,!t) (left t b) (bookR t b)

def RA (b : Branch) (t : Bool) :=
  sectionCost r e c d g z full line (t,t) (bookL t b) (right t b)

def B (b : Branch) (t : Bool) :=
  sectionCost r e c d g z full full (t,t) (bookL t b) (bookR (!t) b)

def LC (b : Branch) (t : Bool) :=
  sectionCost r e c d g z pref full (!t,!t) (pastL t b) (bookR t b)

def RC (b : Branch) (t : Bool) :=
  sectionCost r e c d g z full pref (t,t) (bookL t b) (pastR t b)

def tariff (b : Branch) (t : Bool) :=
  πP*P r e c d g z b t +
  πA*(LA r e c d g z b t + RA r e c d g z b t)/2 +
  πC*(LC r e c d g z b t + RC r e c d g z b t)/2 + πB*B r e c d g z b t

end MIPStar.GapFormal.HalfGap.Paired
end

/-! The same branch can be used on all six charges in their original proportions. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)
variable (g : Observable F) (z : Context F)

theorem charge :
    activeCost r e c d z g = branch.E fun w => coin.E fun t => tariff r e c d g z w t := by
  have flip (f : Bool → ℝ) : coin.E (fun t => f (!t)) = coin.E f := by
    simp [toss,add_comm]
  have h := fix_rare r e c d g z
  have b := h full full (.inl rfl) (.inl rfl) (fun t => (t,t)) (fun _ => rfl)
  have l := h pref full (.inr rfl) (.inl rfl) (fun t => (!t,!t)) flip
  have n := h full pref (.inl rfl) (.inr rfl) (fun t => (t,t)) (fun _ => rfl)
  simp only [activeCost,forms,activePart,add_zero,fix_pp,b,l,n,lock,skew]
  rw [project _ _ _ _ _ _ _ _ _ _ _ pp,project _ _ _ _ _ _ _ _ _ _ _ ar,
    project _ _ _ _ _ _ _ _ _ _ _ al,project _ _ _ _ _ _ _ _ bookL (fun t => bookR (!t)) _ bb,
    project _ _ _ _ _ _ _ _ _ _ _ cright,project _ _ _ _ _ _ _ _ _ _ _ cleft]
  simp only [tariff,P,LA,RA,LC,RC,B,Draw.add,Draw.scale,div_eq_mul_inv,Draw.scale']
  ring
end MIPStar.GapFormal.HalfGap.Paired
end

/-! Recover the address, full packet or challenge prefix seen at fixed marks. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)
variable (z : Context F) (k : Bool) (m : Mark) (t : Bool)

def lineAt (x : ScalePrice.First.Addr F) (a : Lines F) : Prompt F :=
  (front d z.1 (atBit z.1.1 k) (line,m),(a.2,(lineType d z.1 t,0)),Slot.single t x a.1 0)

def fullAt (p : Pair F) (w : Weight F) (u : Packet F) : Prompt F :=
  (front d z.1 (atBit z.1.1 k) (full,m),
    (atBit z.2 k,(fullType d z.1 (Slot.facing k t),high d z.1 m.2 k)),(p,w,u))

def stageIn (y : Private) (j : Step) : Private := ((y.1.1,y.1.2.1,j),y.2)

def prefixAt (p : Pair F) (w : Weight F) (j : Step) (u : Past F j) : Prompt F :=
  (front d z.1 (stageIn (atBit z.1.1 k) j) (pref,m),
    (atBit z.2 k,(fullType d z.1 (Slot.facing (!k) t),high d z.1 m.2 (!k))),Slot.masked j p w u 0)

def ray (n : Noise F) := (n.1.1,n.2)
omit [CharP F 2] [Algebra (ZMod 2) F] [Fintype F]

lemma line_prompt (v : Scene F) :
    go d k z line m t v =
      lineAt d z k m t (Arc.key t v.1.1) (through v.1.2.2.1 (ray (atBit v.2 k))) := by
  simp only [go,answerAt,localData,substitute,prompt,chosen,stageM,signs,lineType,Slot.bit_cast,
    lineAt,ray]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  cases t <;> apply ScalePrice.Feed.geo_ext <;>
    simp [ScalePrice.Feed.mask,ScalePrice.Feed.pick,ScalePrice.Feed.onLine,Slot.single,
      Arc.key,Slot.insert,through]

lemma full_prompt (v : Scene F) :
    go d k z full m (Slot.facing k t) v = fullAt d z k m t v.1.1 v.1.2.1 v.1.2.2 := by
  simp [go,answerAt,localData,substitute,prompt,chosen,stageM,signs,fullAt,ScalePrice.Feed.mask,
    ScalePrice.Feed.onLine]

lemma prior_prompt (v : Scene F) :
    go d k z pref m (Slot.facing (!k) t) v =
      prefixAt d z k m t v.1.1 v.1.2.1 (atBit v.2 k).1.2
        (past (atBit v.2 k).1.2 v.1.2.2.1) := by
  simp only [go,answerAt,localData,substitute,prompt,chosen,stageM,signs,prefixAt,stageIn]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply ScalePrice.Feed.geo_ext <;>
    simp [ScalePrice.Feed.mask,ScalePrice.Feed.onLine,Slot.masked,← ScalePrice.Feed.pref]
end MIPStar.GapFormal.HalfGap.Paired
end

/-! Charge line and full displacement in the same branches as the comparisons. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)
open Connes.Dinur
local notation "N₂" => BridgeJoin.sq
variable (z : Context F) {E : Type} [Fintype E] (u v : Prompt F → E → ℂ) (w : E → ℂ)

/-- Energy of both players' marginal displacements in one active pair. -/
def displacements (i : Form) (x y : Bool → Branch → Mark) (b : Branch) (t : Bool) :=
  (U (Scene F)).E fun h =>
    (N₂ (u (go d false z i (x t b) t h)-w) + N₂ (v (go d true z i (y t b) t h)-w))/2

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma expected (i : Form) (x y : Bool → Branch → Mark) (m : ∀ t, Models (x t) (y t) i i) :
    (branch.E fun a => coin.E fun t => displacements d z u v w i x y a t) =
      (marginalAt d z false i).variation (marginalAt d z true i) u v w := by
  rw [Draw.flip]
  simp only [displacements,div_eq_mul_inv,Draw.add,Draw.scale',Draw.variation,Draw.spread,
    marginalAt,Draw.map_E,Draw.product_E]
  rw [Draw.flip (U Mark) coin,Draw.flip (U Mark) coin]
  congr 2
  · refine Draw.cong _ fun t => ?_
    let h (a : Mark) := (U (Scene F)).E fun s => N₂ (u (go d false z i a t s)-w)
    exact (m t (fun a => h a.1)).trans (first _ _ h)
  · refine Draw.cong _ fun t => ?_
    let h (a : Mark) := (U (Scene F)).E fun s => N₂ (v (go d true z i a t s)-w)
    exact (m t (fun a => h a.2)).trans (second _ _ h)

def linesMove := displacements d z u v w line left right

def booksMove := displacements d z u v w full bookL (fun t => bookR (!t))

def moves (a : Branch) (t : Bool) :=
  l*linesMove d z u v w a t + f*booksMove d z u v w a t

omit [CharP F 2] [Algebra (ZMod 2) F] in
theorem moves_le :
    (branch.E fun a => coin.E fun t => moves d z u v ((localMenu d z).center u v) a t) ≤
      (localMenu d z).W u v := by
  unfold moves linesMove booksMove
  conv_lhs =>
    arg 2
    ext a
    rw [Draw.add,Draw.scale,Draw.scale]
  rw [Draw.add,Draw.scale,Draw.scale,expected d z u v _ _ left right pp,
    expected d z u v _ _ bookL (fun t => bookR (!t)) bb]
  exact Menu.variation (localMenu d z) u v
end MIPStar.GapFormal.HalfGap.Paired
end

/-! A single fixed-branch comparison bound suffices for the whole first step. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)
open ScalePrice.First.Arc (err err_nn)
open Signal (Separate)
open Image (Penalty Exposure)
open Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgeJoin (event event_nn event_le reject)
local notation "N₂" => BridgeJoin.sq
variable {ι κ I : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {price : I → Penalty} (S : Exposure (Feed.game r e c d (Feed.law d)) price ι κ)

def bill (x y : Prompt F) (p : Slot.Test F) : ℝ :=
  err (S.z x y) (S.P x).toProjectors (S.Q y).toProjectors
    (fun _ => true) (fun _ => true) p.1 p.2 + S.D x y

def mass (x y : Prompt F) (_ : Slot.Test F) := Early.moment S x y

/-- Only the comparison estimate at a fixed private context and a single branch remains. -/
def BranchBound : Prop :=
  ∀ (z : Context F) (a : Branch) (w : ι × κ → ℂ),
    0.999*N₂ w ≤ 8610*coin.E (tariff r e c d (bill r e c d S) z a) +
      1292*coin.E (moves d z S.u S.v w a)

lemma balance {x m u t y : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (energy : m ≤ 1.008*x+126*u) (quiet : b*u ≤ 0.628*y)
    (check : 0.999*x ≤ 8610*t+1292*u) :
    0.99999*m ≤ 8690*(y+t) := by
  unfold b at quiet
  linarith only [hu,ht,energy,quiet,check]
variable (z : Context F)

lemma branch_avg (h : BranchBound r e c d S) :
    0.999*N₂ ((localMenu d z).center S.u S.v) ≤
      8610*activeCost r e c d z (bill r e c d S) +
      1292*(localMenu d z).W S.u S.v := by
  let w := (localMenu d z).center S.u S.v
  have a := branch.mono (fun a => h z a w)
  rw [Draw.const,Draw.add,Draw.scale,Draw.scale] at a
  rw [charge]
  exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (moves_le d z S.u S.v)
    (by norm_num)))

lemma charge_nn (g : Observable F) (h : ∀ x y t, 0 ≤ g x y t) :
    0 ≤ activeCost r e c d z g := by
  have k (i j : Form) (p : Draw Mark) : 0 ≤ portion r e c d z g i j p :=
    Draw.nn _ fun _ => Draw.nn _ fun _ => Draw.nn _ fun _ => h _ _ _
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  cases i <;> cases j <;> simp only [activePart,evaluate] <;>
    first | exact le_rfl | exact mul_nonneg (by norm_num [πP,πA,πB,πC,πR,s,l,a,f]) (k _ _ _)

theorem at_context (sep : Image.separationPrice ∈ Set.range price) (h : BranchBound r e c d S) :
    0.99999*given r e c d (mass r e c d S) z ≤
      8690*given r e c d (bill r e c d S) z := by
  let m := localMenu d z
  have le (x y : Prompt F) (t : Slot.Test F) : S.D x y ≤ bill r e c d S x y t :=
    le_add_of_nonneg_left (err_nn ..)
  have ht := charge_nn r e c d z (bill r e c d S) fun x y t =>
    (add_nonneg (BridgeJoin.sq_nonnegative _) (BridgeJoin.sq_nonnegative _)).trans
      ((S.cost x y).full.trans (le x y t))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inactive r e c d z _ S.D le) (by norm_num))
  unfold mass Early.moment
  rw [split_mean r e c d z (fun x => N₂ (S.u x)) (fun y => N₂ (S.v y))]
  exact balance (m.W_nn S.u S.v) ht (m.moment_bound S.u S.v)
    (m.control S.u S.v S.D (S.separation sep)) (branch_avg r e c d S z h)

theorem suffice (sep : Image.separationPrice ∈ Set.range price)
    (h : ∀ (L R : Type) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
      (T : Exposure (Feed.game r e c d (Feed.law d)) price L R), Separate T →
      BranchBound r e c d T) :
    Feed.Sufficient r e c d price := by
  intro L R _ _ _ _ T k
  change 0.99999*(U (Vault F)).E (sample r e c d (mass r e c d T)) ≤
    8690*(U (Vault F)).E (sample r e c d (bill r e c d T))
  rw [observe,observe,← Draw.scale,← Draw.scale]
  exact Draw.mono _ fun z => at_context r e c d T z sep (h _ _ T k)

end MIPStar.GapFormal.HalfGap.Paired
end

/-! The local comparison goal and the fresh independent geometry in each branch. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal Image Connes.Dinur Connes.Dinur.Bridge
open ScalePrice ScalePrice.Decoder Connes.Dinur.BridgeJoin
open Finset Real
open scoped Classical Kronecker MatrixOrder
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open First hiding line
open First.Stage
open First.Slot (Mode Side Geo High)
open Wide (V Answer Lines through readAt Outcome)
open ScalePrice.Wire (uniform_equiv uniform_prod)
variable {F : Type} [Field F] [Fintype F]
local notation "pkts" => U (Packet F)
local notation "dirs" => U (Arc.Bearing F)
local notation "allData" => Draw.product (U (First.Pair F)) (U (First.Weight F))
variable {X Y ι κ I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X Y (Answer F) (Answer F)} {price : I → Penalty} (S : Exposure G price ι κ)
variable (M : Window F X) (N : Window F Y)
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (t : Bool) (p : First.Pair F) (w : First.Weight F) (ξ : ι × κ → ℂ)
local notation "Sᵣ" => transposeExposure S

/-- The six actual observations at one type and one pair of addresses. -/
def tests :=
  πP*atP S M N t (Arc.key t p) +
  πA*(atA S M N t p w r e c + atA Sᵣ N M t p w r e c)/2 +
  πC*(atC S M N t p w r + atC Sᵣ N M t p w r)/2 + πB*atB S M N t p w

/-- Line motion on both sides and motion of the two full prompts in the cross test. -/
def offsets :=
  l*((atL S M t ξ (Arc.key t p) + atL Sᵣ N t (reverse ξ) (Arc.key t p))/2) +
  f*((atF S M t p w ξ + atF Sᵣ N (!t) p w (reverse ξ))/2)

/-- Deterministic displayed windows and an arbitrary hypothetical common state. -/
def Quote :=
  0.999*N₂ ξ ≤
    8610*coin.E (fun i => (allData).E fun a => tests S M N r e c i a.1 a.2) +
    1292*coin.E (fun i => (allData).E fun a => offsets S M N i a.1 a.2 ξ)

def couple (X : Type) : (X × Step) × F ≃ Step × X × F where
  toFun v := (v.1.2,v.1.1,v.2)
  invFun v := ((v.2.1,v.1),v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def stuff (j : Step) (x : Arc.Bearing F) : Noise F := ((x.1,j),x.2)

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma zoom (h : Scene F → ℝ) :
    (U (Scene F)).E h =
      (allData).E fun a => (pkts).E fun z =>
        (U Step).E fun i => (dirs).E fun x =>
          (U Step).E fun j => (dirs).E fun y =>
            h ((a.1,a.2,z),stuff i x,stuff j y) := by
  have t (v : Noise F → ℝ) : (U (Noise F)).E v =
      (U Step).E fun i => (dirs).E fun x => v (stuff i x) := by
    rw [← uniform_equiv (couple (F:=F) (V F)).symm,uniform_prod]
    rfl
  rw [uniform_prod,uniform_prod,Draw.product_E]
  refine Draw.cong _ fun p => ?_
  rw [uniform_prod]
  refine Draw.cong _ fun w => Draw.cong _ fun z => ?_
  rw [uniform_prod,t]
  exact Draw.cong _ fun i => Draw.cong _ fun x => t _

/-- Under a single branch all three displays are fixed functions of their local arguments. -/
def displayL (d : Feed.Control F) (z : Context F) (b : Branch) : Window F (Feed.Prompt F) where
  ray t := lineAt d z false (left t b) t
  book t := fullAt d z false (bookL t b) t
  head t := prefixAt d z false (pastL t b) t

def displayR (d : Feed.Control F) (z : Context F) (b : Branch) : Window F (Feed.Prompt F) where
  ray t := lineAt d z true (right t b) t
  book t := fullAt d z true (bookR t b) t
  head t := prefixAt d z true (pastR t b) t

end MIPStar.GapFormal.HalfGap.Paired
end

/-! The first branch bound given local decoders at paired centers. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal Image Connes.Dinur Connes.Dinur.Bridge
open ScalePrice ScalePrice.Decoder Connes.Dinur.BridgeJoin
open Finset Real
open scoped Classical Kronecker MatrixOrder
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open First hiding line
open First.Stage
open First.Slot (Mode Side Geo High)
open Wide (V Answer Lines through readAt Outcome)
open ScalePrice.Wire (uniform_equiv uniform_prod)
variable {F : Type} [Field F] [Fintype F]
local notation "allData" => Draw.product (U (First.Pair F)) (U (First.Weight F))
variable {X Y ι κ I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X Y (Answer F) (Answer F)} (S : Exposure G rates ι κ)
open HS Matrix
variable (M : Window F X) (N : Window F Y)
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (t : Bool) (p : First.Pair F) (w : First.Weight F) (ξ : ι × κ → ℂ)
local notation "Sᵣ" => transposeExposure S
local notation "R₀" q:arg => rules r e c t p w q
variable (P : Arc.Guess F ι) (Q : Arc.Guess F κ)

lemma hold :
    allowance S M N r e c t p w ξ+75*crossing S M N t p w ξ ≤
    8610*tests S M N r e c t p w+1292*offsets S M N t p w ξ+
    115*(atF Sᵣ N t p w (reverse ξ)-atF Sᵣ N (!t) p w (reverse ξ)) :=
  booked (P_nn ..) (L_nn ..) (L_nn ..) (A_nn ..) (A_nn ..)
    (C_nn ..) (C_nn ..) (F_nn ..) (F_nn ..) (B_nn ..)
    (cross_rate S M N t p w ξ)

theorem charged_pair (q : Fintype.card F = 2^18) (sep : Separate S)
    (o : Offer S M N ξ P Q) :
    (facingCharge S M N r e c p w ξ P Q+
    facingCharge Sᵣ N M r e c p w (reverse ξ) Q P)/2 ≤
      8610*coin.E (fun t => tests S M N r e c t p w)+
      1292*coin.E (fun t => offsets S M N t p w ξ) := by
  rw [toss,toss]
  have x := hold S M N r e c false p w ξ
  have y := hold S M N r e c true p w ξ
  simp only [Bool.not_true,Bool.not_false] at x y
  linarith only [double_charge S M N r e c p w ξ P Q q sep o,x,y]

theorem total_quote (q : Fintype.card F = 2^18) (sep : Separate S)
    (o : Offer S M N ξ P Q) : Quote S M N r e c ξ := by
  have x := oriented S M N r e c ξ P Q q
  have y := oriented Sᵣ N M r e c (reverse ξ) Q P q
  rw [reversed] at y
  have h := (allData).mono fun z => charged_pair S M N r e c z.1 z.2 ξ P Q q sep o
  simp only [div_eq_mul_inv,Draw.scale',Draw.add,Draw.scale] at h
  unfold Quote
  rw [Draw.flip coin,Draw.flip coin]
  linarith only [h,x,y]

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Dilation of the two decoder measurements at a line center. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal Image Connes.Dinur Connes.Dinur.Bridge
open ScalePrice ScalePrice.Decoder Connes.Dinur.BridgeJoin
open Finset Real
open scoped Classical Kronecker MatrixOrder
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
open First hiding line
open First.Stage
open First.Slot (Mode Side Geo High)
open Wide (V Answer Lines through readAt Outcome)
open ScalePrice.Wire (uniform_equiv uniform_prod)
variable {F : Type} [Field F] [Fintype F]
variable {X ι κ I : Type} [Fintype X] [Nonempty X]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X X (Answer F) (Answer F)} (S : Exposure G rates ι κ)
open Enlarge BridgePath
variable (l₁ : Dilation (Outcome F) ι ι) (l₂ : Dilation (Outcome F) κ κ)
    (M N : Window F X) (t : Bool) (a : First.Addr F)
    (p : First.Pair F) (w : First.Weight F) (ξ : ι × κ → ℂ)
local notation "embed" => Enlarge.vec l₁ l₂
local notation "R₁" => Arc.View.line (M.view S.P) t a
local notation "R₂" => Arc.View.line (N.view S.Q) t a

def Rated (R : Arc.Line F ι) (T : Arc.Line F κ) :=
  ∃ (m : POVM (Outcome F) ι) (n : POVM (Outcome F) κ), ∀ v : ι × κ → ℂ,
    Enlarge.fail m n Option.isSome v ≤ 2*16.4^2*Wide.clash v R T ∧
    (1-4/1000)*√(Wide.active v R T m n) ≤ √(2*Wide.clash v R T) +
      4/1000*√(Enlarge.fail m n Option.isSome v)

def DecoderBound (F : Type) [Field F] [Fintype F] :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (R : Arc.Line F ι) (T : Arc.Line F κ), Rated R T

lemma supply_decoders (d : DecoderBound F) (q : Fintype.card F = 2^18) :
    ∃ (P : Projectors (Outcome F) (Fin l₁.n)) (Q : Projectors (Outcome F) (Fin l₂.n)),
    let v := embed (centerP S M N t a)
    (desk v (Arc.wideLine l₁ R₁) (Arc.wideLine l₂ R₂) P+
      desk (reverse v) (Arc.wideLine l₂ R₂) (Arc.wideLine l₁ R₁) Q)/2 ≤
        1879*atP S M N t a := by
  obtain ⟨m,n,k⟩ := d _ _ R₁ R₂
  obtain ⟨P,hp⟩ := Enlarge.realize l₁ m
  obtain ⟨Q,hq⟩ := Enlarge.realize l₂ n
  refine ⟨P,Q,?_⟩
  dsimp only
  let u := centerP S M N t a
  have j := inputs (P_nn S M N t a) (k u).1 (k u).2 (middle_P S M N t a q)
  refine le_trans (le_of_eq ?_) j
  rw [desk,desk,Arc.clash_rev,Arc.clash_grow,← Arc.miss_grow l₁ l₂ u hp hq]
  rw [Arc.predict_grow l₁ l₂ _ R₂ hp,Arc.reverse_vec,Arc.predict_grow l₂ l₁ _ R₁ hq]
  unfold Wide.active subtotal u
  ring

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Identification of extended lenses and uncut extended line measurements. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal Image Connes.Dinur Connes.Dinur.Bridge
open ScalePrice ScalePrice.Decoder Connes.Dinur.BridgeJoin
open Finset Real
open scoped Classical Kronecker MatrixOrder
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
open First hiding line
open First.Stage
open First.Slot (Mode Side Geo High)
open Wide (V Answer Lines through readAt Outcome)
open ScalePrice.Wire (uniform_equiv uniform_prod)
variable {F : Type} [Field F] [Fintype F]
variable {X ι κ I : Type} [Fintype X] [Nonempty X]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X X (Answer F) (Answer F)} (S : Exposure G rates ι κ)
open Enlarge BridgePath
variable (l₁ : Dilation (Outcome F) ι ι) (l₂ : Dilation (Outcome F) κ κ)
    (M N : Window F X) (t : Bool) (a : First.Addr F)
    (p : First.Pair F) (w : First.Weight F) (ξ : ι × κ → ℂ)
local notation "top" => Classical.arbitrary (Answer F)
local notation "T₁" => bigger l₁ l₂ top S
local notation "R₁" => Arc.View.line (M.view S.P) t a
local notation "R₂" => Arc.View.line (N.view S.Q) t a

lemma same_extend {A : Type} [Fintype A] [Nonempty A] [i : DecidableEq A]
    (P : Lens A ι) :
    (extend l₁ (Classical.arbitrary A) P).toProjectors = Arc.grow l₁ P.toProjectors := by
  rw [show i = Classical.typeDecidableEq A from Subsingleton.elim ..]
  rfl

lemma left_line :
    (M.view (T₁).P).line t a = Arc.wideLine l₁ R₁ :=
  funext fun _ => same_extend _ _

lemma right_line :
    (N.view (T₁).Q).line t a = Arc.wideLine l₂ R₂ :=
  funext fun _ => same_extend _ _

end MIPStar.GapFormal.HalfGap.Paired
end
