import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.CastSides
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.IndexedLaw
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.TestImage
import Connes.HalfGap.Lemmas.LinearMatching

/-! Use the unrestricted ideal test before removing the first four rank exceptions. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Feed
open Signal (Draw)
open ScalePrice.First ScalePrice.First.Arc ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Feed (Access side chunk spread mask onLine Width)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (r : Root F) (e : Frame F) (c : Check) (d : Control F)
open ScalePrice.Wire (uniform_prod)

def extra (x y : Prompt F) : ℝ := Stage.tag (¬ Slot.independent x.2.1.1 y.2.1.1)

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma directions (f : V F → V F → ℝ) :
    (U (Vault F)).E (fun z => f (dir false z) (dir true z)) =
      (U (V F)).E (fun x => (U (V F)).E (f x)) := by
  change (U (Vault F)).E (fun z => f z.2.1.1.1 z.2.1.1.2) = _
  rw [uniform_prod]
  dsimp only
  rw [Draw.const,uniform_prod]
  simp only [Draw.const]
  rw [uniform_prod]
  simp only [Draw.const]
  rw [uniform_prod]

lemma surcharge (q : Fintype.card F = 2^18) :
    GapFormal.avg (game r e c d (law d)) extra ≤ Early.limit := by
  rw [physical]
  change (U (Vault F)).E (fun z => Stage.tag (¬Slot.independent (dir false z) (dir true z))) ≤ _
  rw [directions (fun x y => Stage.tag (¬Slot.independent x y))]
  exact (Slot.parallel_bound q).trans_eq (add_comm ..)
open Signal (Separate)
open Image (Penalty Exposure)
open Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgeJoin (event event_nn event_le reject)
local notation "N₂" => BridgeJoin.sq
variable {ι κ I : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {price : I → Penalty} (S : Exposure (game r e c d (law d)) price ι κ)

def checkLoss (s : Vault F) (t : Slot.Test F) :=
  let x := ask d false s
  let y := ask d true s
  err (S.z x y) (S.P x).toProjectors (S.Q y).toProjectors
    (fun _ => true) (fun _ => true) t.1 t.2

def ideal (s : Vault F) := checkLoss r e c d S s (Slot.idealTest r e c d.old (seed d s))

lemma paid (s : Vault F) :
    checkLoss r e c d S s (Slot.actual r e c d.old (seed d s)) =
      Signal.loss S (ask d false s) (ask d true s) := by
  unfold Signal.loss checkLoss
  dsimp only
  rw [plain]
  congr 1
  funext a b
  simp only [reject,game,cell_eq]
  by_cases h : (Slot.actual r e c d.old (seed d s)).1 a =
      (Slot.actual r e c d.old (seed d s)).2 b <;> simp [h]

lemma pay (s : Vault F) :
    ideal r e c d S s ≤
      Signal.loss S (ask d false s) (ask d true s) +
        extra (ask d false s) (ask d true s)*N₂ (S.z (ask d false s) (ask d true s)) := by
  rw [← paid]
  by_cases h : Slot.independent (dir false s) (dir true s)
  · have t : Slot.keep d.old (seed d s) := Slot.eligible h _ _
    have k : extra (ask d false s) (ask d true s) = 0 :=
      if_neg (not_not_intro h)
    simp only [ideal,Slot.actual,if_pos t,k,zero_mul,add_zero,le_refl]
  have k : extra (ask d false s) (ask d true s) = 1 := if_pos h
  rw [k,one_mul]
  exact le_add_of_nonneg_of_le (err_nn ..) (event_le ..)

end MIPStar.GapFormal.HalfGap.Feed
end

/-! It suffices to estimate one uniform vault with arbitrary exposed vectors. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Feed
open Signal (Draw)
open ScalePrice.First ScalePrice.First.Arc ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Feed (Access side chunk spread mask onLine Width)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (r : Root F) (e : Frame F) (c : Check) (d : Control F)
open Signal (Separate)
open Image (Penalty Exposure)
open Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgeJoin (event event_nn event_le reject)
variable {ι κ I : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {price : I → Penalty} (S : Exposure (game r e c d (law d)) price ι κ)

def energy (s : Vault F) :=
  Early.moment S (ask d false s) (ask d true s)

def cost (s : Vault F) :=
  ideal r e c d S s + S.D (ask d false s) (ask d true s)

def Sufficient (price : I → Penalty) : Prop :=
  ∀ (L R : Type) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (S : Exposure (game r e c d (law d)) price L R), Separate S →
      0.99999*(U (Vault F)).E (energy r e c d S) ≤
        8690*(U (Vault F)).E (cost r e c d S)

theorem estimate (h : Sufficient r e c d price) :
    Early.Estimate (game r e c d (law d)) price extra := by
  intro L R _ _ _ _ S sep
  rw [physical,physical,physical,← Draw.add]
  refine (h _ _ S sep).trans (mul_le_mul_of_nonneg_left (Draw.mono _ ?_) (by norm_num))
  exact fun s => add_le_add (pay r e c d S s) le_rfl

theorem bound [Fintype I] (q : Fintype.card F = 2^18) (h : Sufficient r e c d price) :
    (intermediate r e c d).qValue ≤ 1-0.38562 :=
  Early.repeated ((total r e c d _).trans_ne one_ne_zero) (comparison r e c d _)
    (fun _ _ => Stage.tag_nn _) (surcharge r e c d q) (Early.unit (estimate r e c d h))

end MIPStar.GapFormal.HalfGap.Feed
end

/-! Match any observable on local prompts and the unrestricted pair of readings. -/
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

abbrev Observable (F : Type) := Prompt F → Prompt F → Slot.Test F → ℝ

/-- A single unrestricted comparison on the physical vault. -/
def sample (g : Observable F) (s : Vault F) :=
  g (Feed.ask d false s) (Feed.ask d true s) (Slot.idealTest r e c d.old (Feed.seed d s))

/-- The two ordered readings at given modes. -/
def pairTest (t o : Bool) (u : Geo F) (a b : F) (m n : Mode) : Slot.Test F :=
  (Slot.summary r e c false t o u a m n,Slot.summary r e c true t o u b n m)

def draw (g : Observable F) (x y : Entry) (t o : Bool) (z : Back) (v : Aux F) :=
  g (prompt d z false z.1.1 t o x v.1.1 v.2.1 v.2.2.1)
    (prompt d z true z.1.2 t o y v.1.2 v.2.1 v.2.2.2)
    (pairTest r e c t o v.2.1 v.2.2.1 v.2.2.2 (chosen z.1.1 x) (chosen z.1.2 y))

lemma sample_run (g : Observable F) (z : Back) (q : Binary) (v : Aux F) :
    sample r e c d g (run d z q v) = draw r e c d g (player q false) (player q true)
      q.2.2.1.1 q.2.2.1.2 z v := by
  rw [sample,prompt_run,prompt_run,Slot.idealTest,Feed.seed,Feed.playing,Feed.playing,
    chosen_run,chosen_run,Slot.compareAt]
  have h : (Feed.shared (run d z q v)).1 = (lineType d z q.2.2.1.1,fullType d z q.2.2.1.2) := rfl
  rw [h,lineType,fullType,Slot.bit_cast,Slot.bit_cast]
  rfl

theorem interim (g : Observable F) (z : Back) :
    coins.E (fun q => (U (Aux F)).E fun v => sample r e c d g (run d z q v)) =
    table (fun x y => coin.E fun t => coin.E fun o => (U (Aux F)).E
      (draw r e c d g x y t o z)) := by
  simp only [sample_run]
  rw [move,← law]
  rfl

end MIPStar.GapFormal.HalfGap.Paired
end

/-! The complementary placement uses the same two separate cost estimates. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal Image Connes.Dinur Connes.Dinur.Bridge
open ScalePrice.Decoder Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Classical Kronecker MatrixOrder
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
variable {X Y A B ι κ I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X Y A B} {price : I → Penalty} (S : Exposure G price ι κ)

def transposeGame (H : Game X Y A B) : Game Y X B A where
  w y x := H.w x y
  w_nonneg y x := H.w_nonneg x y
  V y x b a := H.V x y a b

omit [Nonempty X] [Nonempty Y] [Fintype A] [Fintype B] in
lemma transpose_weight (H : Game X Y A B) : (transposeGame H).total = H.total :=
  Finset.sum_comm

omit [DecidableEq ι] [DecidableEq κ] in
lemma tensor_symm (a : Op ι) (b : Op κ) (u : ι × κ → ℂ) :
    (b ⊗ₖ a) *ᵥ reverse u = reverse ((a ⊗ₖ b) *ᵥ u) := by
  funext i
  unfold reverse Matrix.mulVec dotProduct
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun j => ?_
  simp only [Equiv.prodComm_apply,kroneckerMap_apply]
  rw [mul_comm (b _ _)]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
lemma reversed_cost {u v : ι × κ → ℂ} {d : ℝ} {a : Op ι} {b : Op κ}
    (h : Cost price (N₂ (u-v)) (N₂ ((a ⊗ₖ b) *ᵥ (u-v))) d) :
    Cost price (N₂ (reverse u-reverse v))
      (N₂ ((b ⊗ₖ a) *ᵥ (reverse u-reverse v))) d := by
  rw [show reverse u - reverse v = reverse (u-v) from rfl,tensor_symm,reversed,reversed]
  exact h

/-- Exchange the exposed sides without changing either derivative component. -/
def transposeExposure : Exposure (transposeGame G) price κ ι where
  P := S.Q
  Q := S.P
  z y x := reverse (S.z x y)
  u y := reverse (S.v y)
  v x := reverse (S.u x)
  D y x := S.D x y
  fix_z y x := by rw [tensor_symm,S.fix_z]
  fix_u y := by rw [tensor_symm,S.fix_v]
  fix_v x := by rw [tensor_symm,S.fix_u]
  norm_u y := by
    rw [reversed,S.norm_v]
    have h : (transposeGame G).μ y = fun x => G.μ x y := by
      funext x
      rw [Game.μ,Game.μ,transpose_weight]
      rfl
    simp only [reversed,rightLaw,leftLaw,h]
  norm_v x := by
    rw [reversed,S.norm_u]
    simp only [reversed,rightLaw,leftLaw,Game.μ,transpose_weight]
    rfl
  cost y x := by
    simp only [show ∀ u v : ι × κ → ℂ, reverse u-reverse v = reverse (u-v) by
      intros; rfl,tensor_symm,reversed]
    rw [add_comm,add_comm (N₂ (_ *ᵥ _))]
    exact S.cost x y

theorem transpose_sep (h : Separate S) : Separate (transposeExposure S) := by
  intro y x
  obtain ⟨a,b,t,m,n⟩ := h x y
  exact ⟨b,a,t.trans (add_comm ..),reversed_cost n,reversed_cost m⟩
end MIPStar.GapFormal.HalfGap.Paired
end

/-! Order the active comparisons at a fixed address pair, type and weight. -/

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
local notation "pts" => U (V F)
variable {X Y ι κ I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X Y (Answer F) (Answer F)} {price : I → Penalty} (S : Exposure G price ι κ)

/-- A deterministic local display, with no access to the partner's seed. -/
structure Window (F X : Type) where
  ray : Bool → First.Addr F → Lines F → X
  book : Bool → First.Pair F → First.Weight F → Packet F → X
  head : Bool → First.Pair F → First.Weight F → (j : Step) → Past F j → X
variable (M : Window F X) (N : Window F Y)

def Window.view (H : X → Lens (Answer F) ι) : Arc.View F ι where
  line t x l := (H (M.ray t x l)).toProjectors
  full t p w z := BridgeHybrid.group (H (M.book t p w z)).toProjectors Slot.chain
  pref t p w j x := BridgeHybrid.group (H (M.head t p w j x)).toProjectors Slot.report
variable {J : Type} [DecidableEq J] (x : X) (y : Y)

/-- Physical comparison cost, including both derivative terms. -/
def watch (f g : Answer F → J) :=
  event (S.z x y) (S.P x).toProjectors (S.Q y).toProjectors (fun a b => decide (f a ≠ g b))
    + S.D x y

omit [Field F] in
lemma d_pos : 0 ≤ S.D x y :=
  (add_nonneg (sq_nonnegative _) (sq_nonnegative _)).trans (S.cost x y).full

omit [Field F] in
lemma watch_nn (f g : Answer F → J) : 0 ≤ watch S x y f g :=
  add_nonneg (event_nn ..) (d_pos S x y)

omit [Field F] in
lemma back (f g : Answer F → J) :
    watch (transposeExposure S) y x g f = watch S x y f g := by
  have h : (fun a b => decide (g a ≠ f b)) = (fun a b => decide (f b ≠ g a)) := by
    funext a b; exact decide_eq_decide.mpr ne_comm
  rw [watch,watch,h]
  exact congrArg (· + S.D x y)
    (reversed_event _ _ _ (fun a b => decide (f a ≠ g b)))
variable (t : Bool) (p : First.Pair F) (w : First.Weight F) (ξ : ι × κ → ℂ)
variable (a : First.Addr F)

/-- Read two independent raw lines at the common point. -/
def atP :=
  (pts).E fun z => (dirs).E fun i => (dirs).E fun j =>
    watch S (M.ray t a (through z i)) (N.ray t a (through z j)) (readAt i.2) (readAt j.2)

def atL :=
  (pts).E fun z => (dirs).E fun i => N₂ (S.u (M.ray t a (through z i))-ξ)

def atF := (pkts).E fun z => N₂ (S.u (M.book t p w z)-ξ)

/-- Two full transcripts at opposite types. -/
def atB :=
  (pkts).E fun z => watch S (M.book t p w z) (N.book (!t) p w z)
    (Arc.init ∘ Slot.chain) (Arc.init ∘ Slot.chain)
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)

/-- One physical line against a full transcript of the same type. -/
def atA :=
  (pkts).E fun z => (dirs).E fun i =>
    watch S (M.ray t (Arc.key t p) (through z.1 i)) (N.book t p w z)
      (fun a => First.payload r e c t p w z.1 (readAt i.2 a)) (Arc.last ∘ Slot.chain)

/-- The prefix player lacks the challenge and the hidden hash. -/
def atC :=
  (U Step).E fun j => (pkts).E fun z =>
    watch S (M.head t p w j (past j z.1)) (N.book t p w z)
      (supply r.sym (z.1 j) z.2 ∘ Slot.report) (triple j ∘ Slot.chain)

end MIPStar.GapFormal.HalfGap.Paired
end

/-! 
A raw point test has the incidence covariance required for the pure center charge. -/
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
local notation "dirs" => U (Arc.Bearing F)
local notation "pts" => U (V F)
variable {X Y ι κ I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X Y (Answer F) (Answer F)} {price : I → Penalty} (S : Exposure G price ι κ)
open Moving
local notation "ρ₀" => ScalePrice.W.s₀

def σ : ℝ := 1/32768

lemma slope : Shift 2.6 ρ₀ σ := by
  constructor <;> norm_num [ScalePrice.W.s₀,σ,Moving.coefficient]

lemma pure_charge : Charge (tiltedH 2.6 (Moving.mid 2.6) 0 ρ₀ σ)
    (2.6-Moving.mid 2.6) 1.63 := by
  apply Charge.check 1.523 9 <;>
    norm_num [tiltedH,Moving.mid,ScalePrice.W.s₀,σ,Charge.partialExp,sum_range_succ,Nat.factorial]

lemma short_charge : Support 1 1.6 := by
  refine ⟨by norm_num,?_⟩
  apply Charge.check 0.99 8 <;> norm_num [Charge.partialExp,sum_range_succ,Nat.factorial]

/-- A common finite price family for the active and unused pairs. -/
def rates : Fin 4 → Penalty :=
  ![separationPrice,Penalty.projected,pure_charge.node,short_charge.funds.node]

lemma sharp : Sharp rates 2.6 (Moving.mid 2.6) 0 ρ₀ σ 1.63 :=
  ⟨slope,by norm_num [Moving.mid],le_rfl,midpoint (by norm_num),pure_charge.funds ⟨2,rfl⟩⟩

abbrev Sample (F : Type) := V F × Arc.Bearing F × Arc.Bearing F

def xline (v : Sample F) := through v.1 v.2.1

def yline (v : Sample F) := through v.1 v.2.2
local notation "lns" => U (Lines F)
local notation "tape" => U (Sample F)
variable (x : Lines F → X) (y : Lines F → Y)

def drawP := (tape).map (fun v => (x (xline v),y (yline v)))

omit [Nonempty X] [Nonempty Y] in
lemma draw_law (h : X × Y → ℝ) :
    (drawP x y).E h = (pts).E fun z => (dirs).E fun i => (dirs).E fun j =>
      h (x (through z i),y (through z j)) := by
  rw [drawP,Draw.map_E,uniform_prod]
  exact Draw.cong _ fun _ => uniform_prod _

omit [Nonempty X] [Nonempty Y] in
lemma correlation (q : Fintype.card F = 2^18) :
    Coupled ((lns).map x) ((lns).map y) (drawP x y) ρ₀ := by
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [draw_law,Draw.map_E]
    simp only [Draw.const]
    exact Wide.across_mean (fun i => h (x i))
  · intro h
    rw [draw_law,Draw.map_E]
    simp only [Draw.const]
    exact Wide.across_mean (fun j => h (y j))
  intro f g a ha
  simp only [draw_law,Moving.variance,Draw.map_E,Draw.scale,Draw.scale']
  have h := Curve.young (pts) (Wide.across (fun i => f (x i))) (Wide.across (fun j => g (y j))) ha
  rw [Wide.across_mean,Wide.across_mean] at h
  refine h.trans ?_
  have k := mul_le_mul_of_nonneg_left (Wide.across_var (fun i => f (x i)) q) ha.le
  have m := mul_le_mul_of_nonneg_left (Wide.across_var (fun j => g (y j)) q) (inv_nonneg.mpr ha.le)
  exact (add_le_add k m).trans_eq (by unfold Moving.variance; ring)

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Pay for one full-to-prefix transfer and retain the original three return costs. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal Image Connes.Dinur Connes.Dinur.Bridge
open ScalePrice ScalePrice.Decoder Connes.Dinur.BridgeJoin
open Finset Real
open scoped Classical Kronecker MatrixOrder
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
open First hiding line
open First.Stage
open First.Slot (Mode Side Geo High)
open Wide (V Answer Lines through readAt Outcome)
open ScalePrice.Wire (uniform_equiv uniform_prod)
variable {F : Type} [Field F] [Fintype F]
variable {X Y ι κ I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X Y (Answer F) (Answer F)} (S : Exposure G rates ι κ)
open HS Matrix Moving First.Stage ScalePrice.Stack
variable {J : Type} [DecidableEq J] [Fintype J]
    (x : X) (y : Y) (f g : Answer F → J)

/-- Data needed to send one correcting-edge mass to a sequential comparison.
Both the prefix and full prompt have separate changing vectors. -/
structure ForwardAt (D : Projectors J κ) (C : Projectors J ι)
    (Y Z V : Matrix κ ι ℂ) (x : ℝ) : Prop where
  push : ∃ Q : Op κ, Orth Q ∧ (∀ i, D.E i*Q = Q*D.E i) ∧
    sqF (V-aligned D C (Q*Y)) ≤ 1.6*x
  plain : wrong D C Z + sqF (Z-Y) + sqF (Z-V) ≤ x

omit [Field F] in
lemma transfer_prefix (sep : Separate S) :
    let E := Stack.miss (readL (S.P x) f) (readR (S.Q y) g)
    N₂ (S.v y-(1-E) *ᵥ (S.both x y *ᵥ S.u x)) ≤ 1.6*watch S x y f g := by
  obtain ⟨a,b,hd,cu,cv⟩ := sep x y
  dsimp only
  rw [read_miss,watch,hd]
  have p : Funds rates 1 (1/((1:ℝ)*1.6-1)) 1.6 := short_charge.funds.funds ⟨3,rfl⟩
  have h := Forward.transfer (S.orth x y)
    (losing_orth (S.P x) (S.Q y) (fun i j => decide (f i ≠ g j)))
    (losing_comm ..) (S.fix_z x y) short_charge (by norm_num) p ⟨1,rfl⟩ cu cv
  simpa only [one_mul,losing_eq] using h

omit [Field F] in
theorem forward_data (sep : Separate S) :
    ForwardAt (HS.coarse (S.Q y).toProjectors g) (flipped (HS.coarse (S.P x).toProjectors f))
      (rect (S.u x))ᵀ (rect (S.z x y))ᵀ (rect (S.v y))ᵀ (watch S x y f g) := by
  refine ⟨⟨(S.Q y).cut,⟨(S.Q y).hermitian,(S.Q y).twice⟩,commute_cut _ _,?_⟩,?_⟩
  · rw [← right_only (S.P x) (S.Q y) (S.fix_u x),← apply_right,← HS.matched,
      ← Matrix.transpose_sub,transpose_sq,← rect_sub,rect_sq]
    exact transfer_prefix S x y f g sep
  · simp only [watch,matched_wrong',read_miss,losing_eq,← Matrix.transpose_sub,
      transpose_sq,← rect_sub,rect_sq,add_assoc]
    exact add_le_add le_rfl (S.cost x y).full

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Moving a weighted bill between two rectangular matrices. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open ScalePrice ScalePrice.First ScalePrice.First.Stage
open Finset SumTest
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]

lemma bill_move (D : Projectors A κ) (K : Projectors G ι)
    (Y Z : Matrix κ ι ℂ) {w : G → A → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hw : ∀ g a, 0 ≤ w g a) (h : ∀ g a, w g a ≤ m) :
    √(Stage.bill D K Y w) ≤ √(Stage.bill D K Z w)+√(m*sqF (Z-Y)) := by
  unfold Stage.bill
  rw [sum_comm,sum_comm (f:=fun g a => w g a*sqF (D.E a*Z*K.E g)),
    ← resolve_l D (Z-Y),Finset.mul_sum]
  refine Signal.sum_triangle
    (fun _ => sum_nonneg fun _ _ => mul_nonneg (hw _ _) (sqF_nn _))
    (fun _ => mul_nonneg hm (sqF_nn _)) ?_
  intro a
  rw [← resolve_r K (D.E a*(Z-Y)),Finset.mul_sum]
  apply (sqrt_le_iff.mp ?_).2
  refine Signal.sum_triangle (fun _ => mul_nonneg (hw _ _) (sqF_nn _))
    (fun _ => mul_nonneg hm (sqF_nn _)) ?_
  intro g
  have e := mul_le_mul_of_nonneg_left
    (pay_diff (D.E a*Y*K.E g) (D.E a*Z*K.E g)) (hw g a)
  rw [← Matrix.sub_mul,← Matrix.mul_sub,← sq_sqrt (hw g a),← mul_pow,mul_add,
    sq_sqrt (hw g a)] at e
  rw [sqrt_mul (hw _ _),sqrt_mul hm]
  refine e.trans ?_
  gcongr
  exact h _ _

omit [DecidableEq κ] in
lemma seq_move (D : Projectors A ι) (K : Projectors G ι)
    (Y Z : Matrix κ ι ℂ) {w : G → A → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hw : ∀ g a, 0 ≤ w g a) (h : ∀ g a, w g a ≤ m) :
    √(seqCost D K Y w) ≤ √(seqCost D K Z w)+√(m*sqF (Z-Y)) := by
  unfold seqCost
  rw [sum_comm,sum_comm (f:=fun g a => w g a*sqF (Z*D.E a*K.E g)),
    ← resolve_r D (Z-Y),Finset.mul_sum]
  refine Signal.sum_triangle
    (fun _ => sum_nonneg fun _ _ => mul_nonneg (hw _ _) (sqF_nn _))
    (fun _ => mul_nonneg hm (sqF_nn _)) ?_
  intro a
  rw [← resolve_r K ((Z-Y)*D.E a),Finset.mul_sum]
  apply (sqrt_le_iff.mp ?_).2
  refine Signal.sum_triangle (fun _ => mul_nonneg (hw _ _) (sqF_nn _))
    (fun _ => mul_nonneg hm (sqF_nn _)) ?_
  intro g
  have e := mul_le_mul_of_nonneg_left
    (pay_diff (Y*D.E a*K.E g) (Z*D.E a*K.E g)) (hw g a)
  rw [← Matrix.sub_mul,← Matrix.sub_mul,← sq_sqrt (hw g a),← mul_pow,mul_add,
    sq_sqrt (hw g a)] at e
  rw [sqrt_mul (hw _ _),sqrt_mul hm]
  refine e.trans ?_
  gcongr
  exact h _ _

end MIPStar.GapFormal.HalfGap.Paired
end

/-! An event read on a line can be paid through its own local vector. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal Image Connes.Dinur Connes.Dinur.Bridge
open ScalePrice ScalePrice.Decoder Connes.Dinur.BridgeJoin
open Finset Real
open scoped Classical Kronecker MatrixOrder
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
open First hiding line
open First.Stage
open First.Slot (Mode Side Geo High)
open Wide (V Answer Lines through readAt Outcome)
open ScalePrice.Wire (uniform_equiv uniform_prod)
variable {F : Type} [Field F] [Fintype F]
variable {X Y ι κ I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X Y (Answer F) (Answer F)} (S : Exposure G rates ι κ)
open HS Matrix

lemma event_move {A B : Type} [Fintype A] [Fintype B]
    (u v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ) (b : A → B → Bool) :
    √(event u P Q b) ≤ √(event v P Q b)+√(N₂ (v-u)) := by
  have h := bill_move Q (flipped P) (rect u)ᵀ (rect v)ᵀ
    (w:=fun a j => Stage.tag (b a j)) (m:=1) (by norm_num)
    (fun _ _ => tag_nn _) (fun a j => by
      change Stage.tag (b a j) ≤ 1
      unfold Stage.tag
      split <;> norm_num)
  rw [one_mul,← Matrix.transpose_sub,transpose_sq,← rect_sub,rect_sq,
    bill_mass,bill_mass,HS.mass_right,HS.mass_right] at h
  simpa only [decide_eq_true_eq,Bool.decide_coe] using h

omit [Field F] in
lemma pay_local {J : Type} [DecidableEq J] (x : X) (y : Y)
    (ξ : ι × κ → ℂ) (f g : Answer F → J) :
    √(event ξ (S.P x).toProjectors (S.Q y).toProjectors (fun i j => decide (f i ≠ g j))) ≤
      √(2*watch S x y f g)+√(N₂ (S.u x-ξ)) := by
  refine (event_move ξ (S.u x) _ _ _).trans (add_le_add_left ?_ _)
  refine (event_move _ (S.z x y) _ _ _).trans ?_
  let a := event (S.z x y) (S.P x).toProjectors (S.Q y).toProjectors
    (fun i j => decide (f i ≠ g j))
  have b : 0 ≤ a := event_nn ..
  have c := sq_nonnegative (S.z x y-S.u x)
  apply le_sqrt_of_sq_le
  change (√a + √(N₂ (S.z x y-S.u x)))^2 ≤ 2*(a+S.D x y)
  linarith only [sq_sqrt b,sq_sqrt c,sq_nonneg (√a-√(N₂ (S.z x y-S.u x))),
    (S.cost x y).full,sq_nonnegative (S.z x y-S.v y)]

end MIPStar.GapFormal.HalfGap.Paired
end
