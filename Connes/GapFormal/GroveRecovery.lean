import Connes.GapFormal.GroveActive

/-! Dinur/paper/costdecode.tex eq:cutoff. Split each matched
scalar difference into the two exclusive terms. The first effect
may be a mean, the second is a projection. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove

section
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

section
variable (X : Op ι) (Y : Op κ)

/-- Vector contribution for a match only on the left. -/
def onlyL := (X ⊗ₖ (1-Y)) *ᵥ v
/-- Signed vector contribution for a match only on the right. -/
def onlyR := ((X-1) ⊗ₖ Y) *ᵥ v

/-- Bound the left contribution by its event mass. -/
lemma bound_L (p : 0 ≤ X) (q : X ≤ 1) (r : Orth Y) :
    N₂ (onlyL v X Y) ≤ pair v X (1-Y) := by
  have g := Moving.orth_complement r
  rw [onlyL,sq_factor,Bridge.gram,Bridge.gram,p.posSemidef.isHermitian.eq,
    g.star,g.sq,← pow_two]
  exact pair_le_l v (sq_contr p q) (proj_pos g)

omit [DecidableEq κ] in
/-- Bound the right contribution by its event mass. -/
lemma bound_R (p : 0 ≤ X) (q : X ≤ 1) (r : Orth Y) :
    N₂ (onlyR v X Y) ≤ pair v (1-X) Y := by
  rw [onlyR,sq_factor,Bridge.gram,Bridge.gram,conjTranspose_sub,conjTranspose_one,
    p.posSemidef.isHermitian.eq,r.star,r.sq,← pow_two]
  rw [show (X-1)^2 = (1-X)^2 by rw [← neg_sub,neg_sq]]
  exact pair_le_l v (sq_contr (sub_nonneg.mpr q) (sub_le_self _ p)) (proj_pos r)

/-- The two exclusive contributions sum to the difference of local actions. -/
lemma product_split : onlyL v X Y + onlyR v X Y =
    (AL).op X *ᵥ v - (BR).op Y *ᵥ v := by
  have h : X ⊗ₖ (1-Y) + (X-1) ⊗ₖ Y = X ⊗ₖ (1:Op κ) - (1:Op ι) ⊗ₖ Y := by
    ext i j
    simp only [kroneckerMap_apply,Matrix.add_apply,Matrix.sub_apply]
    ring
  rw [onlyL,onlyR,← add_mulVec,h,sub_mulVec]; rfl

/-- Orthogonality splits the squared difference into the two exclusive costs. -/
lemma separated (r : Orth Y) :
    N₂ ((AL).op X *ᵥ v - (BR).op Y *ᵥ v) = N₂ (onlyL v X Y) + N₂ (onlyR v X Y) := by
  rw [← product_split,sq_plus]
  have g : ip (onlyL v X Y) (onlyR v X Y) = 0 := by
    rw [onlyL,onlyR,ip_adj,conjTranspose_kronecker,mulVec_mulVec,← mul_kronecker_mul,
      (Moving.orth_complement r).star,Matrix.sub_mul,Matrix.one_mul,r.sq,sub_self,
      kronecker_zero,zero_mulVec]
    simp [ip]
  rw [g,mul_zero,add_zero]

/-- The right matching projector fixes the right contribution. -/
lemma stays (r : Orth Y) : (BR).op Y *ᵥ onlyR v X Y = onlyR v X Y := by
  change ((1:Op ι) ⊗ₖ Y) *ᵥ (((X-1) ⊗ₖ Y) *ᵥ v) = _
  rw [mulVec_mulVec,← mul_kronecker_mul,Matrix.one_mul,r.sq]; rfl

end

/-! Both exclusive outcomes
cost at most the actual disagreement, while the difference costs twice. -/
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "U₀" => (fun a => weight v (m.U a))
local notation "E₁" => (fun a => weight v (m.E a))

section
variable (e)

/-- Mismatch with the first measurement averaged over private lines. -/
def half (x : Point F) (w : Line F) :=
  N₂ v - ∑ i, pair v (((S₁).M x).E i) (((S₂).P x w).E i)

/-- Averaging the one-sided comparison recovers ordinary disagreement. -/
theorem half_total :
    (Pts).E (fun z => (e.lines z).E (half v e M N z)) = e.rawP M N v := by
  rw [← primary_score,mainLoss,ordinary,sub_mulVec,one_mulVec,ip_sub_r,ip_self,valueOp,m_ip]
  have p (x : Point F) (i : F) :
      pair v (((S₁).M x).E i) (((S₂).M x).E i) =
      (e.lines x).E (fun w => pair v (((S₁).M x).E i) (((S₂).P x w).E i)) := by
    rw [Scan.M,Scan.M,Leakage.avg,Leakage.avg,pair_mix_r]; rfl
  unfold half
  simp only [Draw.sub,Draw.const,sum_mulVec,ip_sum_r,primary,Actor.mean_op,
    apart_pair,p,Draw.sum]

variable (D : POVM F ι) (Q : Projectors F κ)
/-- Total unmatched mass of a POVM and a projective measurement. -/
def total := N₂ v - ∑ i, pair v (D.E i) (Q.E i)
/-- Sum of squared component norms over the shared outcome alphabet. -/
def weightAll (Z : Op ι → Op κ → ι × κ → ℂ) := ∑ i, N₂ (Z (D.E i) (Q.E i))

omit [Field F] [DecidableEq F] in
/-- Left exclusive cost is bounded by the mismatch. -/
lemma first : weightAll D Q (onlyL v) ≤ total v D Q := by
  have a (i : F) : D.E i ≤ 1 :=
    (single_le_sum (f:=D.E) (fun j _ => (D.posSemidef j).nonneg)
      (mem_univ i)).trans_eq D.sum_eq_one
  refine (sum_le_sum fun i _ => bound_L v _ _ (D.posSemidef i).nonneg (a i)
    (HS.orth Q i)).trans_eq ?_
  simp only [pair_sub_r,sum_sub_distrib,← pair_sum_l,D.sum_eq_one,pair_one,total]

omit [Field F] [DecidableEq F] in
/-- Right exclusive cost is bounded by the mismatch. -/
lemma second : weightAll D Q (onlyR v) ≤ total v D Q := by
  have a (i : F) : D.E i ≤ 1 :=
    (single_le_sum (f:=D.E) (fun j _ => (D.posSemidef j).nonneg)
      (mem_univ i)).trans_eq D.sum_eq_one
  refine (sum_le_sum fun i _ => bound_R v _ _ (D.posSemidef i).nonneg (a i)
    (HS.orth Q i)).trans_eq ?_
  simp only [pair_sub_l,sum_sub_distrib,← pair_sum_r,Q.sum,pair_one,total]

/-- Difference of the two lifted actions on the vector. -/
def difference (X : Op ι) (Y : Op κ) := (AL).op X *ᵥ v - (BR).op Y *ᵥ v

omit [Field F] [DecidableEq F] in
/-- Total squared difference costs at most twice the mismatch. -/
lemma joint : weightAll D Q (difference v) ≤ 2*total v D Q := by
  rw [two_mul]
  refine le_trans (le_of_eq ?_) (add_le_add (first v D Q) (second v D Q))
  rw [weightAll,weightAll,weightAll,← sum_add_distrib]
  exact sum_congr rfl fun i _ => separated v _ _ (HS.orth Q i)

end

/-! Each scalar branch of
D−Y' uses the same grouped stack, the same point and the actual PVM. -/
section
variable (Z : Op ι → Op κ → ι × κ → ℂ)

/-- Apply a single exclusive comparison branch with a local label weight. -/
def branch (c : Chart F) (a : A) (w : Line F) (t : F) :=
  let x := point c w t
  weight (Z (((S₁).M x).E (f a x)) (((S₂).P x w).E (f a x))) (m.U a)

include d in
/-- Transfer an outcome sum bound to the stack indexed by labels. -/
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
/-- Ordinary disagreement pays for the left branch. -/
lemma branch_L :
    ∑ a, Cloud.size₂ (branch M N m (onlyL v) c a) ≤ e.rawP M N v :=
  (budget_branch v d M N m (onlyL v) 1 (fun D Q => by rw [one_mul]; exact first v D Q)).trans_eq
    (one_mul _)

include d in
/-- Ordinary disagreement pays for the right branch. -/
lemma branch_R :
    ∑ a, Cloud.size₂ (branch M N m (onlyR v) c a) ≤ e.rawP M N v :=
  (budget_branch v d M N m (onlyR v) 1 (fun D Q => by rw [one_mul]; exact second v D Q)).trans_eq
    (one_mul _)

/-- The right branch is supported on the matching outcome. -/
lemma branch_fixed (a : A) (w : Line F) (t : F) :
    ((d.screen ι N a).gate w).test t *ᵥ branch M N m (onlyR v) c a w t =
      branch M N m (onlyR v) c a w t := by
  rw [Design.single]
  unfold branch
  dsimp only
  rw [swap_weight,stays _ _ _ (HS.orth _ _)]

/-- The two branches sum to the local array minus the remote response. -/
lemma branch_sum (a : A) (w : Line F) (t : F) :
    localArray v M m a (point c w t) = branch M N m (onlyL v) c a w t +
      branch M N m (onlyR v) c a w t + (d.screen ι N a).response (weight v (m.U a)) w t := by
  simp only [branch,Cloud.response,Gate.sampled,Design.single,swap_weight]
  simp only [weight,
    ← mulVec_add,product_split,sub_add_cancel]
  rfl

end

/-! Sum over all successful
labels with the correct multiplicity for each of the three terms. -/
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

section

/-- Squared distance from the local prediction to the remote sampled response. -/
def apartCost (a : A) :=
  dist (fun w t => localArray v M m a (point c w t))
    ((d.screen ι N a).response (weight v (m.U a)))

/-- Sum the distances at cost twice the ordinary disagreement. -/
lemma apart_sum :
    ∑ a, apartCost v d M N m a ≤ 2 * e.rawP M N v := by
  refine le_trans (le_of_eq ?_) (budget_branch v d M N m (difference v) 2 (joint v))
  simp only [apartCost,dist,Cloud.size₂,Cloud.response,Gate.sampled,
    Design.single,swap_weight]
  simp only [localArray,branch,difference,Aat,weight,Matrix.mulVec_sub]

variable [CharP F 2] (q : Fintype.card F = 2^18)
include d q

/-- Apply the line cutoff to the two exclusive stacks. -/
lemma stack_cutoff :
    √loss ≤ √(e.rawP M N v)+√h*√(e.rawP M N v)+ratio*√(2*e.rawP M N v) +
      cutoffA*fullD := by
  have p := Costs.bound (fun a => Cloud.size_nn _) (branch_L v d M N m)
  have r := Costs.bound (fun a => Cloud.size_nn _) (branch_R v d M N m)
  have g := Costs.bound (fun a => dist_nn _ _) (apart_sum v d M N m)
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

/-- Obtain the one-sided estimate with the chosen line constants. -/
theorem one_cutoff :
    √loss ≤ √2*W.lineCut*√(e.rawP M N v) + W.cutoff*fullD := by
  refine (stack_cutoff v d M N m q).trans (add_le_add (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right cutoff_cap (by positivity)))
  change _ = √2*((1+√h)/√2 + ratio)*√(e.rawP M N v)
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_add,mul_div_cancel₀ _ (by positivity)]
  ring

end

/-! Physical success estimate
for both orientations and every unnormalized strategy vector. -/
variable [CharP F 2] (q : Fintype.card F = 2^18)

include q d

/-- Combine the two cutoff estimates for arbitrary unnormalized strategy vectors (eq:cutoff). -/
theorem cutoff :
    (1-W.cutoff)*√(err₂ v m n) ≤
    √2*W.lineCut*√(e.rawP M N v)+W.cutoff*√(fail₂ v m n) := by
  let p := √2*W.lineCut*√(e.rawP M N v)
  have hp : 0 ≤ p := by unfold p W.lineCut; positivity
  have a := one_cutoff v d M N m q
  have b := one_cutoff (reverse v) d N M n q
  rw [turnP] at b
  have g := combine_two (sq_nonneg p) (sq_nonneg p)
    (bad_pos v m (S₂)) (bad_pos (reverse v) n (S₁))
    (pair_nn v m.failure_pos zero_le_one) (pair_nn (reverse v) n.failure_pos zero_le_one)
    W.cutoff_range.1.le (by rw [sqrt_sq hp]; exact a) (by rw [sqrt_sq hp]; exact b)
  rw [show (p^2+p^2)/2 = p^2 by ring,sqrt_sq hp,flip_pair] at g
  exact g

end

/-! Dinur/paper/costscaleprice.tex. Isolate only the physical
failure price for the explicit optimal decoder, now that cutoff holds (sec:scaleprice). -/
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Codes

variable [Field F] [DecidableEq F] (s : Fin 18 ↪ F) (b : Bundle F)
local notation "E₀" => (b.geometry s)

/-- Physical failure cost for the optimizer with a half-score fallback. -/
def Priced : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Instruments F ι) (N : Instruments F κ)
    (m : Player (scan (E₀) M) (report s)) (n : Player (scan (E₀) N) (report s))
    (v : ι × κ → ℂ),
    fail₂ v m n ≤ W.wp*(E₀).rawP M N v + W.wj*(E₀).rawJ M N v

omit [Fintype F] [DecidableEq F] in
/-- The decoder accepts exactly the outcomes carrying a label. -/
lemma ok_eq : Codes.ok (F:=F) = Option.isSome := rfl

/-- Under the failure price bound the optimal measurements supply both recovery estimates. -/
theorem recovery [CharP F 2] (q : Fintype.card F = 2^18) (cost : Priced s b) :
    b.Recovers s := by
  intro ι κ _ _ _ _ M N
  obtain ⟨m⟩ := exists_player (scan (E₀) M) (report s)
  obtain ⟨n⟩ := exists_player (scan (E₀) N) (report s)
  refine ⟨m.measurement,n.measurement,fun v => ?_,fun v => ?_⟩
  · rw [ok_eq,actual_fail]
    exact cost ι κ M N m n v
  · rw [ok_eq,actual_fail,actual_loss v (E₀) M N (reading s) m n]
    exact cutoff v (design b s q) M N m n q

end Grove
end MIPStar.GapFormal.ScalePrice
