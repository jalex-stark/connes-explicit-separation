import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.CastSides
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.IndexedLaw
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.PayOut
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Surcharge
import Connes.HalfGap.Game.TestImage
import Connes.HalfGap.Lemmas.LinearMatching

/-! Pure-center comparison and its movement from the fixed branch vector. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal Image Connes.Dinur Connes.Dinur.Bridge
open ScalePrice ScalePrice.Decoder Connes.Dinur.BridgeJoin
open Finset Real
open scoped Classical Kronecker MatrixOrder ComplexOrder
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
variable {X Y ι κ I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X Y (Answer F) (Answer F)} (S : Exposure G rates ι κ)
open Moving Matrix Connes.Dinur.BridgeWalsh
variable {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)}

omit [Field F] in
/-- The rejection set may also depend on hidden sampling coins. -/
lemma tilt (w : Coupled p q μ ScalePrice.W.s₀) :
    μ.E (fun z => weight 2.6 (S.both z.1 z.2)
      (S.z z.1 z.2-p.center q S.u S.v)) ≤ 1.63*E₂ μ S.D := by
  obtain ⟨a,b,C,ha,hb,hV⟩ := local_feasible (p:=p) (q:=q) S sharp.shift.shift sharp.scalar
  have f (i j) : Moving.joint (Moving.left S p) (Moving.right S q) i j *ᵥ S.z i j = S.z i j := by
    rw [product_eq]
    exact S.fix_z ..
  have h := sharp.shift.motion (opposite S p q) w f sharp.nonneg sharp.disp ha hb hV
  have e := h.1.trans (sharp.payment S p q μ)
  have k : N₂ (C-p.center q S.u S.v) ≤ 0 := by
    have k := h.2
    rw [zero_mul] at k
    exact k
  have hc : C = p.center q S.u S.v := sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp
    ((dot_sq _).trans (by rw [le_antisymm k (sq_nonnegative _)]; simp)))
  simpa only [Moving.bill,product_eq,hc] using e

omit [Field F] in
lemma pay_event (x : X) (y : Y) (j : Answer F → Answer F → Bool) (C : ι × κ → ℂ) :
    event C (S.P x).toProjectors (S.Q y).toProjectors j ≤
      1.63*event (S.z x y) (S.P x).toProjectors (S.Q y).toProjectors j +
        weight 2.6 (S.both x y) (S.z x y-C) := by
  have h := projected_event (S.orth x y) (losing_orth (S.P x) (S.Q y) j)
    (losing_comm ..) (S.fix_z x y) (t:=2.6) (by norm_num) C
  rw [losing_eq,losing_eq] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (event_nn ..)) le_rfl)
variable (M : Window F X) (N : Window F Y) (t : Bool) (a : First.Addr F)
local notation "lns" => U (Lines F)

def centerP := ((lns).map (M.ray t a)).center ((lns).map (N.ray t a)) S.u S.v

theorem middle_P (card : Fintype.card F = 2^18) :
    Wide.clash (centerP S M N t a) ((M.view S.P).line t a) ((N.view S.Q).line t a) ≤
      1.63*atP S M N t a := by
  let C := centerP S M N t a
  have e := tilt S (correlation (M.ray t a) (N.ray t a) card)
  rw [E₂,draw_law,draw_law] at e
  simp only [Wide.clash,atP,watch,Draw.add,mul_add]
  refine le_trans ?_ (add_le_add le_rfl e)
  simp only [← Draw.scale,← Draw.add]
  refine Draw.mono _ fun z => Draw.mono _ fun i => Draw.mono _ fun j => ?_
  exact pay_event S (M.ray t a (through z i)) (N.ray t a (through z j))
    (fun b d => decide (readAt i.2 b ≠ readAt j.2 d)) C

lemma centered (ξ : ι × κ → ℂ) :
    N₂ (centerP S M N t a-ξ) ≤
      (atL S M t ξ a+atL (transposeExposure S) N t (reverse ξ) a)/2 := by
  let d := ((lns).map (M.ray t a))
  let e := ((lns).map (N.ray t a))
  have k := d.variation_nn e S.u S.v (d.center e S.u S.v)
  rw [Draw.polarize,sub_self,show N₂ (0 : ι × κ → ℂ) = 0 by simp [BridgeJoin.sq]] at k
  have h : N₂ (centerP S M N t a-ξ) ≤ d.variation e S.u S.v ξ := by
    rw [Draw.polarize]
    exact le_add_of_nonneg_left (by simpa using k)
  refine h.trans_eq ?_
  simp only [Draw.variation,d,e,Draw.spread,Draw.map_E]
  congr 2
  · exact (Wide.across_mean (fun i => N₂ (S.u (M.ray t a i)-ξ))).symm
  · have g (v : ι × κ → ℂ) : N₂ (reverse v - reverse ξ) = N₂ (v-ξ) := reversed (v-ξ)
    simp only [atL,transposeExposure,g]
    exact (Wide.across_mean (fun i => N₂ (S.v (N.ray t a i)-ξ))).symm

end MIPStar.GapFormal.HalfGap.Paired
end

/-! 
The decoder at a line center pays for a one-sided estimate at an arbitrary vector. -/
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
variable (M : Window F X) (N : Window F Y)
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (t : Bool) (p : First.Pair F) (w : First.Weight F) (ξ : ι × κ → ℂ)
local notation "Sᵣ" => transposeExposure S
local notation "A₀" => Arc.View.line (M.view S.P) t (Arc.key t p)
local notation "B₀" => Arc.View.line (N.view S.Q) t (Arc.key t p)
local notation "D₀" => Arc.View.full (N.view S.Q) t p w
local notation "R₀" q:arg => rules r e c t p w q
local notation "pt" => First.payload r e c t p w
variable (P : Arc.Guess F ι) (Q : Arc.Guess F κ)
local notation "Q₀" => Q t (Arc.key t p)
local notation "P₀" => P t (Arc.key t p)

def desk (u : ι × κ → ℂ) (R : Arc.Line F ι) (T : Arc.Line F κ)
    (H : Projectors (Outcome F) ι) :=
  subtotal (Arc.miss u H) (Arc.predict u H T) (Wide.clash u R T)

def side :=
  Arc.miss ξ P₀+41/20*Arc.start ξ P₀ D₀ (Arc.target r e c p w t)

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma L_nn (x : First.Addr F) : 0 ≤ atL S M t ξ x :=
  Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma F_nn : 0 ≤ atF S M t p w ξ := Draw.nn _ fun _ => sq_nonnegative _

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma P_nn (x : First.Addr F) : 0 ≤ atP S M N t x :=
  Draw.nn _ fun _ => Draw.nn _ fun _ => Draw.nn _ fun _ => watch_nn ..

lemma A_nn : 0 ≤ atA S M N t p w r e c :=
  Draw.nn _ fun _ => Draw.nn _ fun _ => watch_nn ..

lemma C_nn : 0 ≤ atC S M N t p w r :=
  Draw.nn _ fun _ => Draw.nn _ fun _ => watch_nn ..

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma B_nn : 0 ≤ atB S M N t p w := Draw.nn _ fun _ => watch_nn ..

include Q in
theorem cost_side (q : Fintype.card F = 2^18) (sep : Separate S) (v : ι × κ → ℂ) :
    2*side S N r e c t p w ξ P ≤
      desk v A₀ B₀ P₀+358*N₂ (v-ξ)+91*atL S M t ξ (Arc.key t p)+
      411*atA S M N t p w r e c+2544*atC S M N t p w r+
      230*atF Sᵣ N t p w (reverse ξ) := by
  refine one_window (sq_nonnegative _) (sq_nonnegative _) (Arc.predict_nn ..)
    (Arc.clash_nn ..) (A_nn ..) (L_nn ..) (C_nn ..) (F_nn ..) ?_ ?_ ?_ ?_
    (Arc.finish ξ P₀ A₀ B₀ D₀ pt) (redemption S M N r e c t p w ξ P₀ q sep)
  · exact miss_change P₀ ξ v Q₀
  · exact pred_change P₀ ξ v B₀
  · exact clash_change ξ v A₀ B₀
  · exact through_line S M N r e c t p w ξ

end MIPStar.GapFormal.HalfGap.Paired
end

/-! 
Shared line center, both directions of the prefix transfer and the cross comparison. -/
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
variable (M : Window F X) (N : Window F Y)
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (t : Bool) (p : First.Pair F) (w : First.Weight F) (ξ : ι × κ → ℂ)
local notation "Sᵣ" => transposeExposure S
local notation "D₁" => Arc.View.full (M.view S.P) t p w
local notation "R₀" q:arg => rules r e c t p w q
variable (P : Arc.Guess F ι) (Q : Arc.Guess F κ)

def Offer :=
  ∀ t a, ∃ v : ι × κ → ℂ,
    (desk v ((M.view S.P).line t a) ((N.view S.Q).line t a) (P t a)+
      desk (reverse v) ((N.view S.Q).line t a) ((M.view S.P).line t a) (Q t a))/2 ≤
        1879*atP S M N t a ∧
    N₂ (v-ξ) ≤ (atL S M t ξ a+atL Sᵣ N t (reverse ξ) a)/2

def allowance :=
  1879*atP S M N t (Arc.key t p)+
  449*((atL S M t ξ (Arc.key t p)+atL Sᵣ N t (reverse ξ) (Arc.key t p))/2)+
  411*((atA S M N t p w r e c+atA Sᵣ N M t p w r e c)/2)+
  2544*((atC S M N t p w r+atC Sᵣ N M t p w r)/2)+
  230*((atF S M t p w ξ+atF Sᵣ N t p w (reverse ξ))/2)

theorem offered (q : Fintype.card F = 2^18) (sep : Separate S) (o : Offer S M N ξ P Q) :
    side S N r e c t p w ξ P+side Sᵣ M r e c t p w (reverse ξ) Q ≤
      allowance S M N r e c t p w ξ := by
  obtain ⟨v,h,d⟩ := o t (Arc.key t p)
  have k := cost_side Sᵣ N M r e c t p w (reverse ξ) Q P q (transpose_sep S sep) (reverse v)
  rw [show N₂ (reverse v-reverse ξ) = N₂ (v-ξ) from reversed (v-ξ)] at k
  exact two_windows (cost_side S M N r e c t p w ξ P Q q sep v) k h d

/-- Transcript cross comparison with its actual left type. -/
def crossing := Arc.cross ξ D₁ ((N.view S.Q).full (!t) p w)

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma flip_cross :
    crossing Sᵣ N M (!t) p w (reverse ξ) = crossing S M N t p w ξ := by
  simp only [crossing,Bool.not_not,Arc.cross,Arc.rev]
  rfl

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma flip_B : atB Sᵣ N M (!t) p w = atB S M N t p w := by
  simp only [atB,Bool.not_not,back]

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma cross_rate :
    75*crossing S M N t p w ξ ≤
      420*atB S M N t p w+120*((atF S M t p w ξ+atF Sᵣ N (!t) p w (reverse ξ))/2) := by
  have h : 75*crossing S M N t p w ξ ≤
      420*atB S M N t p w+120*atF S M t p w ξ :=
    cross_payment (B_nn ..) (F_nn ..) (through_full S M N t p w ξ)
  have k : 75*crossing Sᵣ N M (!t) p w (reverse ξ) ≤
      420*atB Sᵣ N M (!t) p w+120*atF Sᵣ N (!t) p w (reverse ξ) :=
    cross_payment (B_nn ..) (F_nn ..) (through_full Sᵣ N M (!t) p w (reverse ξ))
  rw [flip_cross,flip_B] at k
  linarith only [h,k]

end MIPStar.GapFormal.HalfGap.Paired
end

/-! costtranscript.tex eq:ends. The initial comparison on both full prompts. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open Stage
variable [Field F] [Fintype F]
local notation "Pk" => (Draw.uniform (Packet F))
local notation "ok" => (fun _ => true)
open Wide (V Answer Lines through readAt Outcome)
variable (u : ι × κ → ℂ) (P : Projectors (Outcome F) ι) (Q : Projectors (Outcome F) κ)
  (U : Full F ι) (D : Full F κ) (a b : Outcome F → F)

/-- Use the two initial comparisons to control disagreement of the target values (eq:ends). -/
theorem paired_ends :
    err u P Q Option.isSome Option.isSome a b ≤
      99/100*(41/20*start u P D a+41/20*start (reverse u) Q U b+75*cross u U D) := by
  apply HalfGap.Paired.end_payment (start_nn ..) (start_nn ..) (cross_nn ..)
  have k := lift3 (Pk)
    (w:=fun _ => err u P Q Option.isSome Option.isSome a b)
    (x:=fun z => err u P (D z) Option.isSome ok a init)
    (y:=fun z => err u (U z) (D z) ok ok init init)
    (z:=fun z => err (reverse u) Q (U z) Option.isSome ok b init)
    (fun _ => err_nn ..) (fun _ => err_nn ..) (fun _ => err_nn ..)
    (fun z => by dsimp only; rw [rev]; exact three u P Q (U z) (D z) _ _ _ _ _ _)
  rw [Draw.const] at k
  exact k

end MIPStar.GapFormal.ScalePrice.First.Arc
end

/-! Use the powered game in both orientations and exchange endpoints. -/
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

def facingCharge :=
  side S N r e c false p w ξ P +
  side Sᵣ M r e c true p w (reverse ξ) Q +75*crossing S M N true p w ξ

theorem oriented (q : Fintype.card F = 2^18) :
    999/1000*N₂ ξ ≤
      (allData).E fun z => facingCharge S M N r e c z.1 z.2 ξ P Q := by
  rw [Draw.product_E]
  refine (Arc.old_gap r e ξ (P false) (Q true) q).trans (Draw.mono _ fun x => ?_)
  have h := Arc.at_pair ξ (P false x.1) (Q true x.2) r e c x q _
    (fun w => Arc.paired_ends ξ (P false x.1) (Q true x.2)
      ((M.view S.P).full true x w) ((N.view S.Q).full false x w)
      (Arc.target r e c x w false) (Arc.target r e c x w true))
  refine h.trans_eq ?_
  simp only [facingCharge,side,crossing,Arc.key,ite_true,Bool.false_eq_true,ite_false,
    Draw.add,Draw.const,Bool.not_true,show (Sᵣ).Q = S.P from rfl]
  ring

theorem double_charge (q : Fintype.card F = 2^18) (sep : Separate S)
    (o : Offer S M N ξ P Q) :
    facingCharge S M N r e c p w ξ P Q+
    facingCharge Sᵣ N M r e c p w (reverse ξ) Q P ≤
    allowance S M N r e c false p w ξ+75*crossing S M N false p w ξ+
    (allowance S M N r e c true p w ξ+75*crossing S M N true p w ξ) := by
  have k : crossing Sᵣ N M true p w (reverse ξ) = crossing S M N false p w ξ :=
    flip_cross S M N false p w ξ
  have v : side (transposeExposure Sᵣ) N r e c true p w (reverse (reverse ξ)) P =
      side S N r e c true p w ξ P := rfl
  rw [facingCharge,facingCharge,k,v]
  linarith only [offered S M N r e c false p w ξ P Q q sep o,
    offered S M N r e c true p w ξ P Q q sep o]

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Pay from actual format weights, exchanging the two right-hand full readings. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Real
set_option maxHeartbeats 1000000

lemma booked {p l₁ l₂ a₁ a₂ c₁ c₂ f₁ f₂ f₃ b₁ x : ℝ}
    (hp : 0 ≤ p) (hl : 0 ≤ l₁) (hr : 0 ≤ l₂) (ha : 0 ≤ a₁) (hk : 0 ≤ a₂)
    (hc : 0 ≤ c₁) (hd : 0 ≤ c₂) (hf : 0 ≤ f₁) (hg : 0 ≤ f₂) (hb : 0 ≤ b₁)
    (hx : 75*x ≤ 420*b₁+120*((f₁+f₂)/2)) :
    1879*p+449*((l₁+l₂)/2)+411*((a₁+a₂)/2)+2544*((c₁+c₂)/2)+230*((f₁+f₃)/2)+75*x ≤
      8610*(πP*p+πA*(a₁+a₂)/2+πC*(c₁+c₂)/2+πB*b₁) +
      1292*(l*((l₁+l₂)/2)+f*((f₁+f₂)/2))+115*(f₃-f₂) := by
  unfold πP πA πC πB πR f l a s
  linarith only [hp,hl,hr,ha,hk,hc,hd,hf,hg,hb,hx]

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Analyse with fixed padding and fresh stages and geometry. -/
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
set_option maxRecDepth 2048

def localData (k : Bool) (m : Form) (z : Context F) (v : Noise F) :=
  substitute m (atBit z.1.1 k) (atBit z.2 k) v.1

def answerAt (k : Bool) (z : Context F) (x : Entry) (t o : Bool) (g : Geo F) (v : Noise F) :=
  let p := localData k x.1 z v
  prompt d z.1 k p.1 t o x p.2.1 g v.2

def see (g : Observable F) (z : Context F) (x y : Entry) (t o : Bool) (v : Scene F) :=
  g (answerAt d false z x t o v.1 v.2.1) (answerAt d true z y t o v.1 v.2.2)
    (pairTest r e c t o v.1 v.2.1.2 v.2.2.2 (stageM v.2.1.1.2 x.1) (stageM v.2.2.1.2 y.1))

omit [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
lemma mode_local (x : Entry) (k : Bool) (z : Context F) (v : Noise F) :
    chosen (localData k x.1 z v).1 x = stageM v.1.2 x.1 := by
  rcases x with ⟨m,w⟩
  cases m <;> rfl

lemma refresh_test (g : Observable F) (x y : Entry) (t o : Bool) :
    (U Back).E (fun z => (U (Aux F)).E (draw r e c d g x y t o z)) =
      (U (Context F)).E fun z => (U (Scene F)).E (see r e c d g z x y t o) := by
  rw [refresh x.1 y.1]
  refine Draw.cong _ fun z => Draw.cong _ fun v => ?_
  rw [see,← mode_local x false z v.2.1,← mode_local y true z v.2.2]
  rfl

def given (g : Observable F) (z : Context F) :=
  table (fun x y => coin.E fun t => coin.E fun o => (U (Scene F)).E (see r e c d g z x y t o))

lemma observe (g : Observable F) :
    (U (Vault F)).E (sample r e c d g) = (U (Context F)).E (given r e c d g) := by
  rw [scatter d]
  simp_rw [interim]
  change _ = (U (Context F)).E (fun z => given r e c d g z)
  simp only [given,table,Draw.sum,Draw.scale]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg _ ?_
  simp only [Draw.flip (U Back) (key x y),Draw.flip (U (Context F)) (key x y),
    Draw.flip (U Back) coin,Draw.flip (U (Context F)) coin]
  refine Draw.cong _ fun h => Draw.cong _ fun t => Draw.cong _ fun o => ?_
  exact refresh_test r e c d g _ _ t o

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Couple all four line indices by two independent flips and one fair bit. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096

/-- The horizontal edges join equal types, the diagonals join opposite types.
Their probabilities of changing index can be prescribed independently. -/
abbrev Cycle := Bool × Bool × Bool

def cycle : Draw Cycle := (flipL.product flipR).bind fun z =>
  coin.map (fun i => (i,z))

def x (d : Cycle) (t : Bool) := xor d.1 (if t then xor d.2.1 d.2.2 else false)

def y (d : Cycle) (t : Bool) := xor d.1 (if t then d.2.2 else d.2.1)

def fx (d : Cycle) (t : Bool) := !(y d t)

def fy (d : Cycle) (t : Bool) := !(x d t)

def px (d : Cycle) (t : Bool) := fx d (!t)

def py (d : Cycle) (t : Bool) := fy d (!t)

lemma flip_E (p : Draw Bool) (g : Mark → ℝ) :
    (rel p).E g = p.E fun b => coin.E fun i => g (i,xor i b) := by
  rw [rel,Draw.bind_E,Draw.flip]
  simp only [Draw.map_E]

lemma cyclic (u v : Cycle → Bool) (k : Bool × Bool → Bool) (p : Draw Bool)
    (a : ∀ i j l, xor (u (i,j,l)) (v (i,j,l)) = k (j,l))
    (b : ∀ j l, u (true,j,l) = !(u (false,j,l)))
    (r : ∀ f, (flipL.product flipR).E (fun z => f (k z)) = p.E f) (g : Mark → ℝ) :
    cycle.E (fun d => g (u d,v d)) = (rel p).E g := by
  rw [cycle,Draw.bind_E,flip_E,← r]
  refine Draw.cong _ fun ⟨j,l⟩ => ?_
  rw [Draw.map_E,toss,toss]
  have t (i : Bool) : v (i,j,l) = xor (u (i,j,l)) (k (j,l)) := by
    rw [← a]; cases u (i,j,l) <;> cases v (i,j,l) <;> rfl
  rw [t false,t true,b]
  cases u (false,j,l) <;> simp only [Bool.not_false,Bool.not_true,add_comm]

lemma horizontal (t : Bool) (g : Mark → ℝ) :
    cycle.E (fun d => g (x d t,y d t)) = (rel flipL).E g := by
  apply cyclic (fun d => x d t) (fun d => y d t) Prod.fst
  · intro i j l; cases i <;> cases j <;> cases l <;> cases t <;> rfl
  · intro j l; cases j <;> cases l <;> cases t <;> rfl
  · intro f; simp only [Draw.product_E,Draw.const]

lemma diagonal (t : Bool) (g : Mark → ℝ) :
    cycle.E (fun d => g (fx d t,fy d (!t))) = (rel flipR).E g := by
  apply cyclic (fun d => fx d t) (fun d => fy d (!t)) Prod.snd
  · intro i j l; cases i <;> cases j <;> cases l <;> cases t <;> rfl
  · intro j l; cases j <;> cases l <;> cases t <;> rfl
  · intro f; simp only [Draw.product_E,Draw.const]

lemma idem_E (g : Mark → ℝ) : (rel idem).E g = coin.E (fun i => g (i,!i)) := by
  rw [flip_E,idem,bias_E]
  simp [toss]

lemma indep (g : Mark → ℝ) : (rel coin).E g = coin.E (fun i => coin.E (fun j => g (i,j))) := by
  rw [related]
  simp [coin,Draw.uniform]

lemma xlink (t : Bool) (g : Mark → ℝ) :
    cycle.E (fun d => g (x d t,fy d t)) = (rel idem).E g := by
  rw [idem_E,← (marginal flipL (fun i => g (i,!i))).1]
  exact horizontal t (fun z => g (z.1,!z.1))

lemma ylink (t : Bool) (g : Mark → ℝ) :
    cycle.E (fun d => g (fx d t,y d t)) = (rel idem).E g := by
  rw [idem_E,show coin.E (fun i => g (i,!i)) = coin.E (fun i => g (!i,i)) by
    simp [toss,add_comm],← (marginal flipL (fun i => g (!i,i))).2]
  exact horizontal t (fun z => g (!z.2,z.2))

abbrev Chars := Mark × Mark

def chars : Draw Chars := (coin.product coin).product (coin.product flipC)

def cl (d : Chars) := d.1.1

def cr (d : Chars) := d.1.2

def fl (d : Chars) := d.2.1

def fr (d : Chars) := !d.2.1

def pl (d : Chars) := xor (!d.2.1) d.2.2

def pr (d : Chars) := xor d.2.1 d.2.2

lemma ch (g : Mark → ℝ) :
    chars.E (fun d => g (cl d,cr d)) = (rel coin).E g ∧
    chars.E (fun d => g (cl d,fr d)) = (rel coin).E g ∧
    chars.E (fun d => g (fl d,cr d)) = (rel coin).E g ∧
    chars.E (fun d => g (fl d,fr d)) = (rel idem).E g ∧
    chars.E (fun d => g (pl d,fr d)) = (rel flipC).E g ∧
    chars.E (fun d => g (fl d,pr d)) = (rel flipC).E g := by
  simp only [chars,Draw.product_E,cl,cr,fl,fr,pl,pr,flip_E,Draw.const]
  simp [flipC,idem,bias_E,toss]
  repeat' constructor
  all_goals ring

abbrev Branch := Cycle × Chars

def branch := cycle.product chars

def left (t : Bool) (d : Branch) : Mark := (x d.1 t,cl d.2)

def right (t : Bool) (d : Branch) : Mark := (y d.1 t,cr d.2)

def bookL (t : Bool) (d : Branch) : Mark := (fx d.1 t,fl d.2)

def bookR (t : Bool) (d : Branch) : Mark := (fy d.1 t,fr d.2)

def pastL (t : Bool) (d : Branch) : Mark := (px d.1 t,pl d.2)

def pastR (t : Bool) (d : Branch) : Mark := (py d.1 t,pr d.2)
open Form

def Models (l r : Branch → Mark) (u v : Form) :=
  ∀ g : Mark × Mark → ℝ, branch.E (fun d => g (l d,r d)) = (key u v).E g

theorem joined (u v : Form) (i j : Cycle → Bool) (k m : Chars → Bool)
    (p : ∀ g : Mark → ℝ, cycle.E (fun z => g (i z,j z)) = (rel (byIndex u v)).E g)
    (q : ∀ g : Mark → ℝ, chars.E (fun z => g (k z,m z)) = (rel (byRole u v)).E g) :
    Models (fun z => (i z.1,k z.2)) (fun z => (j z.1,m z.2)) u v := by
  intro g
  rw [branch,Draw.product_E,key,Draw.map_E,Draw.product_E]
  rw [← p]
  exact Draw.cong _ fun z => q (fun w => g ((i z,w.1),(j z,w.2)))

theorem pp (t : Bool) : Models (left t) (right t) line line :=
  joined _ _ (fun z => x z t) (fun z => y z t) cl cr (horizontal t) (fun g => (ch g).1)

theorem ar (t : Bool) : Models (left t) (bookR t) line full :=
  joined _ _ (fun z => x z t) (fun z => fy z t) cl fr (xlink t) (fun g => (ch g).2.1)

theorem al (t : Bool) : Models (bookL t) (right t) full line :=
  joined _ _ (fun z => fx z t) (fun z => y z t) fl cr (ylink t) (fun g => (ch g).2.2.1)

theorem bb (t : Bool) : Models (bookL t) (bookR (!t)) full full :=
  joined _ _ (fun z => fx z t) (fun z => fy z (!t)) fl fr
    (diagonal t) (fun g => (ch g).2.2.2.1)

theorem cright (t : Bool) : Models (bookL t) (pastR t) full pref :=
  joined _ _ (fun z => fx z t) (fun z => py z t) fl pr
    (diagonal t) (fun g => (ch g).2.2.2.2.2)

theorem cleft (t : Bool) : Models (pastL t) (bookR t) pref full :=
  joined _ _ (fun z => px z t) (fun z => fy z t) pl fr
    (by simpa only [Bool.not_not] using diagonal (!t)) (fun g => (ch g).2.2.2.2.1)

end MIPStar.GapFormal.HalfGap.Paired
end
