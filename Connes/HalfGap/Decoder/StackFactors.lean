import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.GateSupport
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Dinur/paper/costdecode.tex and costgrove.tex. Transfer from
U to E for the entire alphabet before the orientation average. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)

/-- Apply a local label factor on the first tensor component (sec:label). -/
def weight (X : Op ι) := (AL).op X *ᵥ v

/-- Transfer the factor into the left side of a tensor pairing (sec:label). -/
lemma weighted_pair (X : Op ι) (Y : Op κ) : pair (weight v X) 1 Y = pair v (Bridge.gram X) Y := by
  change pair ((X ⊗ₖ (1:Op κ)) *ᵥ v) 1 Y = _
  rw [pair_factor,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one]; rfl

/-- Compute the squared weighted norm using the Gram operator (sec:label). -/
lemma weighted_sq (X : Op ι) : N₂ (weight v X) = pair v (Bridge.gram X) 1 := by
  rw [← pair_one,weighted_pair]

/-- A right operator passes through a left weight (sec:label). -/
lemma swap_weight (X : Op ι) (Y : Op κ) :
    (BR).op Y *ᵥ weight v X = weight ((BR).op Y *ᵥ v) X := by
  rw [weight,weight,mulVec_mulVec,mulVec_mulVec,(Actor.apart X Y).eq]

/-- Control total movement between the two label weights by failure (sec:label). -/
lemma total_move :
    ∑ a, N₂ (weight v (m.U a) - weight v (m.E a)) ≤ pair v m.failure 1 := by
  have p (X Y : Op ι) : weight v X - weight v Y = weight v (X-Y) := by
    rw [weight,weight,weight,map_sub,sub_mulVec]
  simp only [p,weighted_sq,← pair_sum_l]
  exact pair_le_l v m.gram_move zero_le_one

/-- Mismatch of the opposite readout after weighting by a label factor (sec:label). -/
def miss (T : A → Op ι) (a : A) :=
  (d.screen ι N a).cost (weight v (T a))

omit [Fintype A] in
/-- Each weighted mismatch is nonnegative (sec:label). -/
lemma miss_nn (T : A → Op ι) (a : A) :
    0 ≤ miss v d N T a := Cloud.nonneg _ _

/-- The successful weights recover the total prediction error (sec:label). -/
lemma actual_bad :
    ∑ a, miss v d N m.E a = badPred v m (scan e N) := by
  simp only [miss,Design.screen_cost,weighted_pair,Player.gram_E,badPred]

/-- Pass from successful to unweighted label factors at a cost of root failure (sec:label). -/
theorem transfer :
    √(∑ a, miss v d N m.U a) ≤ √(badPred v m (scan e N)) + √(pair v m.failure 1) := by
  rw [← actual_bad v d M N m]
  exact ((Costs.root (miss_nn v d N m.E)).plus (Costs.bound
    (fun a => sq_nonnegative _) (total_move v M m))).cover (miss_nn v d N m.U)
    (fun a => Cloud.triangle _ _ _)

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex. Drop the prediction factors
after grouping by the scalar. The same lemma works on residual vectors. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

/-- Collect squared weighted norms into a sum of Gram operators (sec:label). -/
lemma sum_weight (X : A → Op ι) :
    ∑ a, N₂ (weight v (X a)) = pair v (∑ a, Bridge.gram (X a)) 1 := by
  simp only [weighted_sq,pair_sum_l]

/-- The unweighted label factors do not increase total energy (sec:label). -/
lemma sum_U : ∑ a, N₂ (weight v (m.U a)) ≤ N₂ v := by
  rw [sum_weight]
  simp only [Player.gram_U,m.sumT]
  exact (pair_le_l v m.P_le zero_le_one).trans_eq (pair_one v)

/-- Group labels by their scalar prediction before dropping the factors (sec:label). -/
lemma drop (x : B → ι × κ → ℂ) (g : A → B) :
    ∑ a, N₂ (weight (x (g a)) (m.U a)) ≤ ∑ b, N₂ (x b) := by
  refine le_trans (b:=∑ a, ∑ b, N₂ (weight (x b) (m.U a))) ?_ ?_
  · refine sum_le_sum fun a _ => single_le_sum (f:=fun b => N₂ (weight (x b) (m.U a)))
      (fun _ _ => sq_nonnegative _) (mem_univ _)
  rw [sum_comm]
  exact sum_le_sum fun b _ => sum_U _ m
variable (S R)

/-- First player's mean point effect lifted to the joint space (sec:label). -/
def Aat (x : Point F) (i : F) := (AL).op ((S.M x).E i)

/-- Second player's mean point effect lifted to the joint space (sec:label). -/
def Bat (x : Point F) (i : F) := (BR).op ((R.M x).E i)

/-- Difference of the two point effects applied to the vector (sec:label). -/
def offset (x : Point F) (i : F) := (Aat (κ:=κ) S x i - Bat (ι:=ι) R x i) *ᵥ v

/-- The mean sum of squared offsets is the point discrepancy (sec:label). -/
lemma mean_gap [Field F] :
    (Pts).E (fun x => ∑ i, N₂ (offset v S R x i)) = gapCost v S R := by
  rw [gapCost,meanGap,m_ip]
  refine Draw.cong _ fun x => ?_
  rw [sum_mulVec,ip_sum_r]
  refine sum_congr rfl fun i _ => (form_sq ?_ _).symm
  rw [Aat,Bat,conjTranspose_sub,((AL).positive (mean_pos S x i)).posSemidef.isHermitian.eq,
    ((BR).positive (mean_pos R x i)).posSemidef.isHermitian.eq]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex eq:largeractive. The constant part
of the error is bounded by the discrepancy between the two mean readouts. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)

/-- Weight the local prediction array by the square root of a label effect (eq:largeractive). -/
def localArray (a : A) (x : Point F) :=
  weight (Aat (κ:=κ) (S₁) x (f a x) *ᵥ v) (m.U a)

/-- Apply the remote point prediction to a weighted vector (eq:largeractive). -/
def remoteArray (e : Geometry F) (f : A → Point F → F) (X : Op ι) (a : A) (z : Point F) :=
  Bat (ι:=ι) (scan e N) z (f a z) *ᵥ weight v X

/-- The mean local array gives the success weight by slackness (eq:largeractive). -/
lemma local_mean (a : A) :
    (Pts).mean (localArray v M m a) = weight v (m.E a) := by
  unfold localArray weight Aat
  simp only [mulVec_mulVec,← map_mul,← apply_mix,Actor.mix_op,m_left]
  rw [← m.U_mean]
  rfl

include d in
omit [Fintype A] in
/-- The mean remote array equals the overall response of the parameter tests (eq:largeractive). -/
lemma remote_mean (X : Op ι) (a : A) :
    (Pts).mean (remoteArray v N e f X a) =
    (d.screen ι N a).overall (weight v X) := by
  rw [Design.response_mean]
  unfold remoteArray Bat
  simp only [← apply_mix,Actor.mix_op]
  rfl

/-- Sum the squared mean displacements over all labels (eq:largeractive). -/
def driftSum := ∑ a, (d.screen ι N a).drift (weight v (m.U a)) (weight v (m.E a))

/-- Bound the total displacement by the discrepancy of the two mean readouts (eq:largeractive). -/
lemma drift_bound : driftSum v d M N m ≤ gapCost v (S₁) (S₂) := by
  rw [← mean_gap]
  refine le_trans (b:=∑ a, (Pts).E fun x =>
    N₂ (weight (offset v (S₁) (S₂) x (f a x)) (m.U a))) ?_ ?_
  · refine sum_le_sum fun a _ => ?_
    rw [Cloud.drift,← local_mean,← remote_mean,← mean_diff]
    refine ((Pts).jensen _).trans_eq (Draw.cong _ fun x => ?_)
    rw [localArray,remoteArray,Bat,swap_weight,offset,sub_mulVec]
    simp only [weight,Matrix.mulVec_sub,Bat]
  · rw [← Draw.sum]
    exact Draw.mono _ fun x => drop m (offset v (S₁) (S₂) x) (fun a => f a x)

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex eq:largeractive. The price of
replacing an individual sampled answer by its point mean is C. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Nonempty F] (S : Scan F ι) (v : ι → ℂ)
local notation "Pts" => (Draw.uniform (Point F))

/-- Squared change from a sampled line effect to its point mean (eq:largeractive). -/
def changeAt (x : Point F) (w : Line F) (i : F) :=
  N₂ ((S.M x).E i *ᵥ v - (S.P x w).E i *ᵥ v)

omit [Nonempty F] in
/-- Compute the contribution to directional variance of a single letter (eq:largeractive). -/
lemma directional (x : Point F) (i : F) :
    (S.lines x).E (fun w => changeAt S v x w i) =
    ip v ((S.M x).E i *ᵥ v) - N₂ ((S.M x).E i *ᵥ v) := by
  have h : (S.lines x).mean (fun w => (S.P x w).E i *ᵥ v) = (S.M x).E i *ᵥ v :=
    (apply_mix (S.lines x) (fun w => (S.P x w).E i) v).symm
  simp only [changeAt,sq_sub,Draw.sub,Draw.add,Draw.const,Draw.scale,
    ScalePrice.Leakage.energy v (HS.orth _ _),← Draw.mean_ip,h,ip_self]
  ring

omit [Nonempty F] in
/-- Sum changes over letters at a fixed point (eq:largeractive). -/
lemma sum_change (x : Point F) :
    (S.lines x).E (fun w => ∑ i, changeAt S v x w i) =
    N₂ v - ip v ((∑ i, ((S.M x).E i)^2) *ᵥ v) := by
  simp only [Draw.sum,directional,sum_sub_distrib,← ip_sum_r,← sum_mulVec,
    (S.M x).sum_eq_one,one_mulVec,ip_self]
  rw [sum_mulVec,ip_sum_r]
  simp only [form_sq (mean_star S x _)]

/-- Averaging all changes yields the primary variance form (eq:largeractive). -/
theorem total_change :
    (Pts).E (fun x => (S.lines x).E (fun w => ∑ i, changeAt S v x w i)) =
      ip v (Channel.variance (primary S) *ᵥ v) := by
  simp only [sum_change,Draw.sub,Draw.const,Channel.variance,primary,sub_mulVec,
    one_mulVec,ip_sub_r,ip_self,m_ip]

/-- Any one predicted letter per point costs at most the full primary variance (eq:largeractive). -/
theorem single_change (f : Point F → F) :
    (Pts).E (fun x => (S.lines x).E (fun w => changeAt S v x w (f x))) ≤
      ip v (Channel.variance (primary S) *ᵥ v) := by
  rw [← total_change]
  exact Draw.mono _ fun x => Draw.mono _ fun w =>
    single_le_sum (f:=changeAt S v x w) (fun _ _ => sq_nonnegative _) (mem_univ _)

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex eq:largeractive. Use the opposite
factor C on each stacked vector and keep the corresponding local effect. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₂" => (scan e N)

/-- Distance from the weighted remote point array to the sampled response (eq:largeractive). -/
def remoteChange (T : A → Op ι) (a : A) :=
  dist c (remoteArray v N e f (T a) a) ((d.screen ι N a).response (weight v (T a)))

omit [Fintype A] in
/-- Each remote squared distance is nonnegative (eq:largeractive). -/
lemma remote_nn (T : A → Op ι) (a : A) : 0 ≤ remoteChange v d N T a :=
  dist_nn _ _ _

omit [Fintype A] in
/-- Control a single weighted distance using the opposite variance (eq:largeractive). -/
lemma remote_cap (T : A → Op ι) (a : A) :
    remoteChange v d N T a ≤ pair v (Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
  let H := (BR).reader (S₂)
  let u := weight v (T a)
  have p := single_change H u (f a)
  have g : H.lines = through c := d.lines
  rw [g,through_E c (fun x w => changeAt H u x w (f a x))] at p
  have y : ip u (Channel.variance (primary H) *ᵥ u) =
      pair v (Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
    rw [← weighted_pair]
    unfold H
    rw [Actor.var_op]
    rfl
  refine (le_of_eq ?_).trans (p.trans_eq y)
  refine Draw.cong _ fun w => Draw.cong _ fun t => ?_
  unfold H changeAt
  rw [Actor.mean_op,Cloud.response,Gate.sampled,Design.single]
  rfl

/-- Sum weighted distances while retaining the Gram weight on the local side (eq:largeractive). -/
theorem remote_total (T : A → Op ι) :
    ∑ a, remoteChange v d N T a ≤
    pair v (∑ a, Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
  rw [pair_sum_l]
  exact sum_le_sum fun a _ => remote_cap v d N T a

/-- Variation of the remote line means for one weighted label (eq:largeractive). -/
def moving (T : A → Op ι) (a : A) :=
  (d.screen ι N a).variation (weight v (T a))

/-- Bound stacked variation using remote changes and mismatch (eq:largeractive). -/
theorem moving_cost [CharP F 2] (q : Fintype.card F = 2^18) (T : A → Op ι) :
    √(∑ a, moving v d N T a) ≤
      (1+ratio)*√(pair v (∑ a, Bridge.gram (T a)) (Channel.variance (primary (S₂)))) +
      ratio*√h*√(∑ a, miss v d N T a) := by
  have r := ratio_nn
  have a := Costs.bound (remote_nn v d N T) (remote_total v d N T)
  have b := Costs.root (miss_nn v d N T)
  refine ((a.scale (by positivity : 0 ≤ 1+ratio)).plus
    (b.scale (by positivity : 0 ≤ ratio*√h))).cover (fun a => var_nn _ _) ?_
  exact fun a => Cloud.line_cost c _ _ _ q

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex eq:largeractive. Complete the
square in L−hD before averaging the two orientations. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Solve the active quadratic bound by completing a square (eq:largeractive). -/
lemma square_active {l n D g : ℝ} (p : 0 ≤ l) (a : 0 ≤ n) (b : 0 ≤ D) (c : 0 ≤ g)
    (e : l ≤ g+(√(2*n)+√(3/2)*edge*D)^2+2*h*√l*D) :
    √l ≤ √(g + 2*n) + cutoffB*D := by
  let t := √(h^2+3/2*edge^2)
  have ep := edge_nn
  have hp := h_pos
  have ht : 0 ≤ t := sqrt_nonneg _
  have y : √(3/2)*edge ≤ t := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by norm_num)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have f := mul_le_mul (sqrt_le_sqrt (le_add_of_nonneg_left c : 2*n ≤ g+2*n)) y
    (by positivity) (sqrt_nonneg _)
  suffices r : √l - h*D ≤ √(g+2*n)+t*D by
    unfold cutoffB
    unfold t at r
    linarith only [r]
  apply le_of_sq_le_sq _ (by positivity)
  unfold t
  rw [sub_sq,sq_sqrt p,add_sq,sq_sqrt (by positivity),mul_pow,mul_pow,
    sq_sqrt (by positivity)]
  rw [add_sq,sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt (by norm_num)] at e
  unfold t at f
  linarith only [e,mul_le_mul_of_nonneg_right f b]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex eq:largeractive. Sum the label
inequality before using Cauchy and keeping S+P/2 in the price. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Sum the active inequalities over labels before using Cauchy–Schwarz (eq:largeractive). -/
theorem all_active :
    loss ≤ gapCost v (S₁) (S₂) + (∑ a, moving v d N m.E a) +
      (∑ a, moving v d N m.U a)/2 + 2*h*√loss*fullD := by
  have g := sum_le_sum (s:=univ) fun a _ =>
    (d.screen ι N a).active (weight v (m.U a)) (weight v (m.E a))
  simp only [sum_add_distrib,← Finset.sum_div, mul_assoc,← Finset.mul_sum] at g
  have p := sum_sqrt_mul_sqrt_le univ (miss_nn v d N m.E) (miss_nn v d N m.U)
  have k := p.trans (mul_le_mul_of_nonneg_left (transfer v d M N m) (sqrt_nonneg _))
  have l := mul_le_mul_of_nonneg_left k (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h_pos.le)
  rw [← actual_bad v d M N m] at l ⊢
  have b := drift_bound v d M N m
  unfold miss moving driftSum at *
  linarith only [b,l,g]

/-- Total variation over labels is nonnegative (eq:largeractive). -/
lemma move_nn (T : A → Op ι) : 0 ≤ ∑ a, moving v d N T a :=
  sum_nonneg fun _ _ => var_nn _ _

/-- The retained effect pays for success and half the total label effect (eq:largeractive). -/
lemma retained_pair :
    51/100*(pair v m.P V₂/2 + pair v m.good V₂) ≤ pair v m.N V₂ := by
  have p := pair_le_l v m.retained (Player.primary_pos (S₂))
  rw [pair_smul_l,pair_add_left,pair_smul_l] at p
  linarith only [p]

/-- Bound the two stacked variations using the retained pairing (eq:largeractive). -/
theorem moved [CharP F 2] (q : Fintype.card F = 2^18) :
    (∑ a, moving v d N m.E a) + (∑ a, moving v d N m.U a)/2 ≤
      (√(2*pair v m.N V₂)+√(3/2)*edge*fullD)^2 := by
  have a := moving_cost v d N q m.E
  have b := moving_cost v d N q m.U
  simp only [Player.gram_E,actual_bad] at a
  simp only [Player.gram_U,m.sumT] at b
  have p := Player.primary_pos (S₂)
  refine stacked (move_nn ..) (move_nn ..) (pair_nn v m.good_pos p)
    (pair_nn v m.P_pos p) (by positivity) ?_ ?_ (retained_pair v M N m)
  · exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sqrt_nonneg _)) edge_nn))
  · exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (transfer v d M N m) edge_nn))

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex eq:largeractive, first alternative.
The useful squared input is twice the P loss minus twice v_W. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Discrepancy plus twice the retained pairing with opposite variance (eq:largeractive). -/
def work := gapCost v (S₁) (S₂) + 2*pair v m.N V₂

/-- Mean residual pairing with opposite variance (eq:largeractive). -/
def vW := (pair v m.W V₂ + pair v V₁ n.W)/2

/-- Point discrepancy is nonnegative (eq:largeractive). -/
lemma gap_nn : 0 ≤ gapCost v (S₁) (S₂) := ip_pos (meanGap_pos _ _) _

/-- The retained variance budget is nonnegative (eq:largeractive). -/
lemma work_nn : 0 ≤ work v M N m := by
  exact add_nonneg (gap_nn ..) (mul_nonneg (by norm_num)
    (pair_nn v m.N_pos (Player.primary_pos _)))

/-- The mean residual pairing is nonnegative (eq:largeractive). -/
lemma vW_nn : 0 ≤ vW v M N m n :=
  div_nonneg (add_nonneg (pair_nn v m.W_pos (Player.primary_pos _))
    (pair_nn v (Player.primary_pos _) n.W_pos)) (by norm_num)

/-- Express the averaged budget as twice the point loss minus the residual term
(eq:largeractive). -/
lemma active_split :
    (work v M N m + work (reverse v) N M n)/2 = 2*e.rawP M N v - 2*vW v M N m n := by
  have a := discrepancy v e M N
  have b := discrepancy (reverse v) e N M
  rw [turnP,show reverse (reverse v) = v from rfl] at b
  have l : inputV v (S₁) = pair v V₁ 1 := (left_form v V₁).symm
  have r : inputV (reverse v) (S₂) = pair v 1 V₂ := (right_form v V₂).symm
  rw [l,r] at a b
  rw [work,work,vW,Player.W,Player.W,pair_sub_l,pair_sub_r,flip_pair]
  linarith only [a,b]
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q d

/-- Active estimate for one orientation (eq:largeractive). -/
theorem one_active :
    √loss ≤ √(work v M N m) + cutoffB*fullD := by
  refine square_active (bad_pos ..) (pair_nn v m.N_pos (Player.primary_pos _))
    (by positivity) (gap_nn v M N) ?_
  linarith only [all_active v d M N m,moved v d M N m q]

/-- Active estimate after combining both player orientations (eq:largeractive). -/
theorem larger_active :
    (1-cutoffB)*√(err₂ v m n) ≤
      √(2*e.rawP M N v-2*vW v M N m n) + cutoffB*√(fail₂ v m n) := by
  have g := combine_two (work_nn v M N m) (work_nn (reverse v) N M n)
    (bad_pos ..) (bad_pos ..) (pair_nn v m.failure_pos zero_le_one)
    (pair_nn (reverse v) n.failure_pos zero_le_one) B_nn
    (one_active v d M N m q) (one_active (reverse v) d N M n q)
  rw [active_split,flip_pair] at g
  exact g

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex eq:cutoff. Split each matched
scalar difference into the two exclusive terms. The first effect
may be a mean, the second is a projection. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable (X : Op ι) (Y : Op κ)

/-- The two exclusive contributions sum to the difference of local actions (eq:cutoff). -/
lemma product_split : onlyL v X Y + onlyR v X Y =
    (AL).op X *ᵥ v - (BR).op Y *ᵥ v := by
  have h : X ⊗ₖ (1-Y) + (X-1) ⊗ₖ Y = X ⊗ₖ (1:Op κ) - (1:Op ι) ⊗ₖ Y := by
    ext i j
    simp only [kroneckerMap_apply,Matrix.add_apply,Matrix.sub_apply]
    ring
  rw [onlyL,onlyR,← add_mulVec,h,sub_mulVec]; rfl

/-- Orthogonality splits the squared difference into the two exclusive costs (eq:cutoff). -/
lemma separated (r : Orth Y) :
    N₂ ((AL).op X *ᵥ v - (BR).op Y *ᵥ v) = N₂ (onlyL v X Y) + N₂ (onlyR v X Y) := by
  rw [← product_split,sq_plus]
  have g : ip (onlyL v X Y) (onlyR v X Y) = 0 := by
    rw [onlyL,onlyR,ip_adj,conjTranspose_kronecker,mulVec_mulVec,← mul_kronecker_mul,
      (Moving.orth_complement r).star,Matrix.sub_mul,Matrix.one_mul,r.sq,sub_self,
      kronecker_zero,zero_mulVec]
    simp [ip]
  rw [g,mul_zero,add_zero]

/-- The right matching projector fixes the right contribution (eq:cutoff). -/
lemma stays (r : Orth Y) : (BR).op Y *ᵥ onlyR v X Y = onlyR v X Y := by
  change ((1:Op ι) ⊗ₖ Y) *ᵥ (((X-1) ⊗ₖ Y) *ᵥ v) = _
  rw [mulVec_mulVec,← mul_kronecker_mul,Matrix.one_mul,r.sq]; rfl

end Grove
end MIPStar.GapFormal.Dim17
end
