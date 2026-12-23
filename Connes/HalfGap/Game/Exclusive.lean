import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Compared
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Gate
import Connes.HalfGap.Game.GrovePlayer
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.Tariff
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Group by prediction and split the two kinds of error. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open ScalePrice.Decoder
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
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open ScalePrice.Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open HalfGap.Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)

/-- Weight the local prediction array by the square root of a label effect (eq:largeractive). -/
def localArray (a : A) (x : Point F) :=
  weight (Aat (κ:=κ) (S₁) x (f a x) *ᵥ v) (m.U a)

/-- The mean local array gives the success weight by slackness (eq:largeractive). -/
lemma local_mean (a : A) :
    (Pts).mean (localArray v M m a) = weight v (m.E a) := by
  unfold localArray weight Aat
  simp only [mulVec_mulVec,← map_mul,← apply_mix,Actor.mix_op,m_left]
  rw [← m.U_mean]
  rfl
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open ScalePrice.Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable (X : Op ι) (Y : Op κ)

/-- Vector contribution for a match only on the left (eq:cutoff). -/
def onlyL := (X ⊗ₖ (1-Y)) *ᵥ v

/-- Signed vector contribution for a match only on the right (eq:cutoff). -/
def onlyR := ((X-1) ⊗ₖ Y) *ᵥ v

/-- Bound the left contribution by its event mass (eq:cutoff). -/
lemma bound_L (p : 0 ≤ X) (q : X ≤ 1) (r : Orth Y) :
    N₂ (onlyL v X Y) ≤ pair v X (1-Y) := by
  have g := Moving.orth_complement r
  rw [onlyL,sq_factor,Bridge.gram,Bridge.gram,p.posSemidef.isHermitian.eq,
    g.star,g.sq,← pow_two]
  exact pair_le_l v (sq_contr p q) (proj_pos g)

omit [DecidableEq κ] in
/-- Bound the right contribution by its event mass (eq:cutoff). -/
lemma bound_R (p : 0 ≤ X) (q : X ≤ 1) (r : Orth Y) :
    N₂ (onlyR v X Y) ≤ pair v (1-X) Y := by
  rw [onlyR,sq_factor,Bridge.gram,Bridge.gram,conjTranspose_sub,conjTranspose_one,
    p.posSemidef.isHermitian.eq,r.star,r.sq,← pow_two]
  rw [show (X-1)^2 = (1-X)^2 by rw [← neg_sub,neg_sq]]
  exact pair_le_l v (sq_contr (sub_nonneg.mpr q) (sub_le_self _ p)) (proj_pos r)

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
  have g : RI (onlyL v X Y) (onlyR v X Y) = 0 := by
    rw [onlyL,onlyR,ip_adj,conjTranspose_kronecker,mulVec_mulVec,← mul_kronecker_mul,
      (Moving.orth_complement r).star,Matrix.sub_mul,Matrix.one_mul,r.sq,sub_self,
      kronecker_zero,zero_mulVec]
    simp [BridgeWalsh.ip]
  rw [g,mul_zero,add_zero]

/-- The right matching projector fixes the right contribution (eq:cutoff). -/
lemma stays (r : Orth Y) : (BR).op Y *ᵥ onlyR v X Y = onlyR v X Y := by
  change ((1:Op ι) ⊗ₖ Y) *ᵥ (((X-1) ⊗ₖ Y) *ᵥ v) = _
  rw [mulVec_mulVec,← mul_kronecker_mul,Matrix.one_mul,r.sq]; rfl
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open ScalePrice.Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open HalfGap.Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
variable (e)

/-- Mismatch with the first measurement averaged over private lines (eq:cutoff). -/
def half (x : Point F) (w : Line F) :=
  N₂ v - ∑ i, pair v (((S₁).M x).E i) (((S₂).P x w).E i)

/-- Averaging the one-sided comparison recovers ordinary disagreement (eq:cutoff). -/
theorem half_total :
    (Pts).E (fun z => (e.lines z).E (half v e M N z)) = e.rawP M N v := by
  have p (x : Point F) (i : F) :
      pair v (((S₁).M x).E i) (((S₂).M x).E i) =
      (e.lines x).E (fun w => pair v (((S₁).M x).E i) (((S₂).P x w).E i)) := by
    rw [Scan.M,Scan.M,Leakage.avg,Leakage.avg,pair_mix_r]; rfl
  unfold half
  simp only [Geometry.rawP,Draw.sub,Draw.const,p,Draw.sum]
variable (D : POVM F ι) (Q : Projectors F κ)

/-- Total unmatched mass of a POVM and a projective measurement (eq:cutoff). -/
def total := N₂ v - ∑ i, pair v (D.E i) (Q.E i)

/-- Sum of squared component norms over the shared outcome alphabet (eq:cutoff). -/
def weightAll (Z : Op ι → Op κ → ι × κ → ℂ) := ∑ i, N₂ (Z (D.E i) (Q.E i))

omit [Field F] [DecidableEq F] in
/-- Left exclusive cost is bounded by the mismatch (eq:cutoff). -/
lemma first : weightAll D Q (onlyL v) ≤ total v D Q := by
  have a (i : F) : D.E i ≤ 1 :=
    (single_le_sum (f:=D.E) (fun j _ => (D.posSemidef j).nonneg)
      (mem_univ i)).trans_eq D.sum_eq_one
  refine (sum_le_sum fun i _ => bound_L v _ _ (D.posSemidef i).nonneg (a i)
    (HS.orth Q i)).trans_eq ?_
  simp only [pair_sub_r,sum_sub_distrib,← pair_sum_l,D.sum_eq_one,pair_one,total]

omit [Field F] [DecidableEq F] in
/-- Right exclusive cost is bounded by the mismatch (eq:cutoff). -/
lemma second : weightAll D Q (onlyR v) ≤ total v D Q := by
  have a (i : F) : D.E i ≤ 1 :=
    (single_le_sum (f:=D.E) (fun j _ => (D.posSemidef j).nonneg)
      (mem_univ i)).trans_eq D.sum_eq_one
  refine (sum_le_sum fun i _ => bound_R v _ _ (D.posSemidef i).nonneg (a i)
    (HS.orth Q i)).trans_eq ?_
  simp only [pair_sub_l,sum_sub_distrib,← pair_sum_r,Q.sum,pair_one,total]

/-- Difference of the two lifted actions on the vector (eq:cutoff). -/
def difference (X : Op ι) (Y : Op κ) := (AL).op X *ᵥ v - (BR).op Y *ᵥ v

omit [Field F] [DecidableEq F] in
/-- Total squared difference costs at most twice the mismatch (eq:cutoff). -/
lemma joint : weightAll D Q (difference v) ≤ 2*total v D Q := by
  rw [two_mul]
  refine le_trans (le_of_eq ?_) (add_le_add (first v D Q) (second v D Q))
  rw [weightAll,weightAll,weightAll,← sum_add_distrib]
  exact sum_congr rfl fun i _ => separated v _ _ (HS.orth Q i)

end
end MIPStar.GapFormal.HalfGap.Grove
end

/-! The sharp cutoff with the degree thirteen and dimension seventeen constants. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Product of the centered incidence ratio and the root cutoff (eq:largeractive). -/
def edge := ratio*√h

/-- Cutoff coefficient from the two exclusive branches (eq:largeractive). -/
def cutoffA := h + edge

/-- The incidence correction is nonnegative (eq:largeractive). -/
lemma edge_nn : 0 ≤ edge := mul_nonneg ratio_nn (sqrt_nonneg _)

/-- Compare the exclusive coefficient with the chosen line cutoff (eq:largeractive). -/
theorem cutoff_cap : cutoffA ≤ Settlement.cutoff := by
  rw [cutoffA,edge,ratio,← sqrt_mul (by norm_num [HalfGap.W.s₀] : 0 ≤ HalfGap.W.s₀/(1-HalfGap.W.s₀)),
    ← le_sub_iff_add_le',sqrt_le_iff]
  norm_num [h,HalfGap.W.s₀,Settlement.cutoff]
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open ScalePrice.Decoder
variable (v : ι × κ → ℂ)
open HalfGap.Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
variable (Z : Op ι → Op κ → ι × κ → ℂ)

/-- Apply a single exclusive comparison branch with a local label weight (eq:cutoff). -/
def branch (c : Chart F) (a : A) (w : Line F) (t : F) :=
  let x := point c w t
  weight (Z (((S₁).M x).E (f a x)) (((S₂).P x w).E (f a x))) (m.U a)

include d in
/-- Transfer an outcome sum bound to the stack indexed by labels (eq:cutoff). -/
lemma budget_branch (r : ℝ)
    (b : ∀ (D : POVM F ι) (Q : Projectors F κ), weightAll D Q Z ≤ r * total v D Q) :
    ∑ a, Cloud.size₂ (branch M N m Z c a) ≤ r * e.rawP M N v := by
  rw [← half_total,d.lines,through_E,← Draw.scale]
  simp only [Cloud.size₂,← Draw.sum,← Draw.scale]
  refine Draw.mono _ fun w => Draw.mono _ fun t => ?_
  let x := point c w t
  let D := (S₁).M x
  let Q := (S₂).P x w
  exact (drop m (fun i => Z (D.E i) (Q.E i)) (fun a => f a x)).trans (b D Q)

include d in
/-- Ordinary disagreement pays for the left branch (eq:cutoff). -/
lemma branch_L :
    ∑ a, Cloud.size₂ (branch M N m (onlyL v) c a) ≤ e.rawP M N v :=
  (budget_branch v d M N m (onlyL v) 1 (fun D Q => by rw [one_mul]; exact first v D Q)).trans_eq
    (one_mul _)

include d in
/-- Ordinary disagreement pays for the right branch (eq:cutoff). -/
lemma branch_R :
    ∑ a, Cloud.size₂ (branch M N m (onlyR v) c a) ≤ e.rawP M N v :=
  (budget_branch v d M N m (onlyR v) 1 (fun D Q => by rw [one_mul]; exact second v D Q)).trans_eq
    (one_mul _)

/-- The right branch is supported on the matching outcome (eq:cutoff). -/
lemma branch_fixed (a : A) (w : Line F) (t : F) :
    ((d.screen ι N a).gate w).test t *ᵥ branch M N m (onlyR v) c a w t =
      branch M N m (onlyR v) c a w t := by
  rw [Design.single]
  unfold branch
  dsimp only
  rw [swap_weight,stays _ _ _ (HS.orth _ _)]

/-- The two branches sum to the local array minus the remote response (eq:cutoff). -/
lemma branch_sum (a : A) (w : Line F) (t : F) :
    localArray v M m a (point c w t) = branch M N m (onlyL v) c a w t +
      branch M N m (onlyR v) c a w t + (d.screen ι N a).response (weight v (m.U a)) w t := by
  simp only [branch,Cloud.response,Gate.sampled,Design.single,swap_weight]
  simp only [weight,
    ← mulVec_add,product_split,sub_add_cancel]
  rfl
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open ScalePrice.Decoder
variable (v : ι × κ → ℂ)
open HalfGap.Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Squared distance from the local prediction to the remote sampled response (eq:cutoff). -/
def apartCost (a : A) :=
  dist c (localArray v M m a) ((d.screen ι N a).response (weight v (m.U a)))

/-- Sum the distances at cost twice the ordinary disagreement (eq:cutoff). -/
lemma apart_sum :
    ∑ a, apartCost v d M N m a ≤ 2 * e.rawP M N v := by
  refine le_trans (le_of_eq ?_) (budget_branch v d M N m (difference v) 2 (joint v))
  simp only [apartCost,dist,Cloud.size₂,Cloud.response,Gate.sampled,
    Design.single,swap_weight]
  simp only [localArray,branch,difference,Aat,weight,Matrix.mulVec_sub]
variable [CharP F 2] (q : Fintype.card F = 2^18)
include d q

/-- Apply the line cutoff to the two exclusive stacks (eq:cutoff). -/
lemma stack_cutoff :
    √loss ≤ √(e.rawP M N v)+√h*√(e.rawP M N v)+ratio*√(2*e.rawP M N v) +
      cutoffA*fullD := by
  have p := Costs.bound (fun a => Cloud.size_nn _) (branch_L v d M N m)
  have r := Costs.bound (fun a => Cloud.size_nn _) (branch_R v d M N m)
  have g := Costs.bound (fun a => dist_nn _ _ _) (apart_sum v d M N m)
  have s : Costs (fun a => √(miss v d N m.U a)) fullD :=
    (Costs.root (miss_nn v d N m.U)).trans (transfer v d M N m)
  have k : 0 ≤ cutoffA := add_nonneg h_pos.le edge_nn
  conv_lhs => rw [← actual_bad v d M N m]
  refine (((p.plus (r.scale (sqrt_nonneg _))).plus
    (g.scale ratio_nn)).plus (s.scale k)).cover (miss_nn v d N m.E) fun a => ?_
  have b := (d.screen ι N a).cutoff c (weight v (m.U a)) (localArray v M m a)
    (branch M N m (onlyL v) c a) (branch M N m (onlyR v) c a)
    (branch_sum v d M N m a) (branch_fixed v d M N m a) q
  rw [local_mean] at b
  exact b

def leading := 1+√h+√(2*HalfGap.W.s₀/(1-HalfGap.W.s₀))

omit d q [CharP F 2] in
lemma leading_nn : 0 ≤ leading := by unfold leading; positivity

theorem one_cutoff :
    √loss ≤ leading*√(e.rawP M N v) + Settlement.cutoff*fullD := by
  refine (stack_cutoff v d M N m q).trans (add_le_add (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right cutoff_cap (by positivity)))
  rw [leading,ratio,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_div_assoc,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open ScalePrice.Decoder
variable (v : ι × κ → ℂ)
open HalfGap.Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q d

/-- Combine the two cutoff estimates for arbitrary unnormalized strategy vectors (eq:cutoff). -/
theorem cutoff :
    (1-Settlement.cutoff)*√(err₂ v m n) ≤
    leading*√(e.rawP M N v)+Settlement.cutoff*√(fail₂ v m n) := by
  let p := leading*√(e.rawP M N v)
  have hp : 0 ≤ p := mul_nonneg leading_nn (sqrt_nonneg _)
  have a := one_cutoff v d M N m q
  have b := one_cutoff (reverse v) d N M n q
  rw [turnP] at b
  have g := ScalePrice.Grove.combine_two (c:=Settlement.cutoff) (sq_nonneg p) (sq_nonneg p)
    (bad_pos v m (S₂)) (bad_pos (reverse v) n (S₁))
    (pair_nn v m.failure_pos zero_le_one) (pair_nn (reverse v) n.failure_pos zero_le_one)
    (by norm_num [Settlement.cutoff]) (by rw [sqrt_sq hp]; exact a) (by rw [sqrt_sq hp]; exact b)
  rw [show (p^2+p^2)/2 = p^2 by ring,sqrt_sq hp,flip_pair] at g
  exact g

end
end MIPStar.GapFormal.HalfGap.Grove
end

/-! Dilation preserves comparisons and the tested stack, including changes of vector. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Padding
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
open Connes.Dinur.BridgePath ScalePrice.Enlarge
variable {ι κ L D X K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype L] [Fintype D] [Fintype X]
  (l : Dilation L ι ι) (r : Dilation L κ κ)
  [Nonempty X] [DecidableEq D] (b : D)
  {G : Game X X D D} {price : K → Penalty} (S : Exposure G price ι κ)
local notation "big" => bigger l r b S
local notation "liftV" => ScalePrice.Enlarge.vec l r
open Exterior

lemma center (p : Draw X) :
    p.center p (big).u (big).v = liftV (p.center p S.u S.v) := by
  simp only [Draw.center,Draw.mean,bigger,ScalePrice.Enlarge.vec,Matrix.mulVec_smul,
    mulVec_add,mulVec_sum]

lemma variation (p : Draw X) (u : ι × κ → ℂ) :
    p.variation p (big).u (big).v (liftV u) = p.variation p S.u S.v u := by
  simp only [Draw.variation,Draw.spread,bigger,ScalePrice.Enlarge.diff,len]
variable (x y : X) (u : ι × κ → ℂ) (m : D → D → Bool)

lemma event_vec :
    losing ((big).P x) ((big).Q y) m *ᵥ liftV u =
      liftV (losing (S.P x) (S.Q y) m *ᵥ u) := by
  unfold losing BridgeWalsh.select
  rw [sum_mulVec,sum_mulVec]
  unfold ScalePrice.Enlarge.vec
  rw [mulVec_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · change (_ ⊗ₖ _) *ᵥ (_ *ᵥ _) = _ *ᵥ ((_ ⊗ₖ _) *ᵥ _)
    rw [mulVec_mulVec,mulVec_mulVec,← mul_kronecker_mul,← mul_kronecker_mul]
    simp only [bigger,extend_W]
  · rw [zero_mulVec,zero_mulVec,Matrix.mulVec_zero]

lemma compare {A : Type} [DecidableEq A] (f g : D → A) :
    outputMiss big x y f g *ᵥ liftV u = liftV (outputMiss S x y f g *ᵥ u) :=
  event_vec l r b S x y u _

lemma depth_eq (q : Exterior.Rates) :
    depth big x y (losing ((big).P x) ((big).Q y) m) q =
    depth S x y (losing (S.P x) (S.Q y) m) q := by
  have a (x : X) : (big).u x = liftV (S.u x) := rfl
  have c (y : X) : (big).v y = liftV (S.v y) := rfl
  simp only [depth,a,c,sub_mulVec,one_mulVec,ScalePrice.Enlarge.diff,event_vec,len]
end MIPStar.GapFormal.HalfGap.Padding
end

/-! Pull back the solo term and both final comparisons to arbitrary POVMs. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Padding
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
open Connes.Dinur.BridgePath ScalePrice.Enlarge
variable {ι κ L D X K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype L] [Fintype D] [Fintype X]
  (l : Dilation L ι ι) (r : Dilation L κ κ)
  [Nonempty X] [DecidableEq D] (b : D)
  {G : Game X X D D} {price : K → Penalty} (S : Exposure G price ι κ)
local notation "big" => bigger l r b S
local notation "liftV" => ScalePrice.Enlarge.vec l r
open ScalePrice.Decoder
variable (M : POVM L ι) (N : POVM L κ) (s : L → Bool)
  (U : ι × κ → ℂ)

/-- Probability of precisely one successful decoder. -/
def soloCost :=
  (pair U (1-stop M s) (stop N s)+pair U (stop M s) (1-stop N s))/4

/-- A joint event on one original decoder POVM and an opposite full measurement. -/
def mass (M : POVM L ι) (K : Projectors D κ) (u : ι × κ → ℂ) (bad : D → L → Bool) :=
  ∑ a, ∑ w, if bad w a then pair u (M.E a) (K.E w) else 0
variable {M N l r} {P : Projectors L (Fin l.n)} {Q : Projectors L (Fin r.n)}
  (hp : Pull l M P) (hq : Pull r N Q)

lemma pull_rest (hp : Pull l M P) :
    l.Wᴴ*(1-failure P s)*l.W = 1-stop M s := by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,l.iso,hp.stop_eq]

include hp hq in
lemma soloCost_eq :
    (pair (liftV U) (1-failure P s) (failure Q s)+pair (liftV U) (failure P s) (1-failure Q s))/4 =
      soloCost M N s U := by
  rw [ScalePrice.Enlarge.vec,pair_factor,pair_factor,pull_rest _ hp,pull_rest _ hq,
    hp.stop_eq,hq.stop_eq]
  rfl
variable (A : Lens D ι) (B : Lens D κ) (m : D → L → Bool)

include hp in
lemma right {r : Dilation L κ κ} :
    HS.mass (extend r b B).toProjectors (HS.flipped P) (HS.rect (ScalePrice.Enlarge.vec l r U))ᵀ m =
      mass M B.toProjectors U m := by
  unfold Pull at hp
  rw [HS.mass_right]
  simp only [BridgeJoin.event,mass,ScalePrice.Enlarge.vec,pair_factor,compressed,hp]

include hq in
lemma left {l : Dilation L ι ι} :
    HS.mass (extend l b A).toProjectors (HS.flipped Q) (HS.rect (ScalePrice.Enlarge.vec l r U)) m =
      mass N A.toProjectors (reverse U) m := by
  unfold Pull at hq
  rw [HS.mass_left,BridgeJoin.event,sum_comm]
  simp only [mass,ScalePrice.Enlarge.vec,pair_factor,compressed,hq,ScalePrice.Grove.flip_pair]

end MIPStar.GapFormal.HalfGap.Padding
end
