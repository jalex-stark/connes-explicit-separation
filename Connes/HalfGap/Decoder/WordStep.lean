import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.GateSupport
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE
import Mathlib.Algebra.QuadraticDiscriminant

/-! Dinur/paper/costenergy.tex eq:wordtransfer. The two norm
terms depend on a single iterate of the local channel each. -/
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
local notation "AL" => (Actor.left (ι:=ι) κ)
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))
variable (U V : ι × κ → ℂ) (T : Scan F ι) (H : Scan F κ)
local notation "aP" => (primary T)
local notation "bP" => (primary H)
variable (j : ℕ) (X : Op ι) (Y : Op κ)

/-- View the iterated mean channel as a real linear map (eq:wordtransfer). -/
def repLin : Op ι →ₗ[ℝ] Op ι where
  toFun := repeatL T j
  map_add' := rep_add T j
  map_smul' := by
    intro c x
    change repeatL T j (c • x) = c • repeatL T j x
    induction j with
    | zero => rfl
    | succ j ih => rw [next,next,ih,L_scale]

/-- Expand the iterated Gram operator by appending one measurement (eq:wordtransfer). -/
theorem rep_conj :
    repeatL H (j+1) (Yᴴ*Y) =
    mix (Pts).w (fun z => ∑ a,
      repeatL H j ((Y*bP z a)ᴴ*(Y*bP z a))) := by
  rw [prev]
  change repLin H j (L H (Yᴴ*Y)) = mix _ (fun z => ∑ a,
    repLin H j ((Y*bP z a)ᴴ*(Y*bP z a)))
  simp only [L,mix,map_sum,map_smul,conjTranspose_mul,primary,mean_star,Matrix.mul_assoc]

/-- Open the next left iterate on a vector (eq:wordtransfer). -/
theorem step_left :
    pair v (repeatL T (j+1) X) 1 =
    (Pts).E (fun z => ∑ a, pair ((AL).op (aP z a) *ᵥ v) (repeatL T j X) 1) := by
  rw [next]
  simp only [primary,left_factor v _ _ (mean_star T _ _),L,pair_mix_l,pair_sum_l,Draw.E]

omit [DecidableEq ι] in
/-- Open the next right iterate with its accumulated factor (eq:wordtransfer). -/
theorem step_right :
    pair v X (repeatL H (j+1) (Yᴴ*Y)) =
    (Pts).E (fun z => ∑ a, pair v X
      (repeatL H j ((Y*bP z a)ᴴ*(Y*bP z a)))) := by
  rw [rep_conj]
  simp only [pair_mix_r,pair_sum_r,Draw.E]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costenergy.tex eq:wordtransfer. Iterate Cauchy
jointly with the remote factor. The factors are read in reverse order
on the two sides, so the cross term is exactly K raised to j. -/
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
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))
variable (U V : ι × κ → ℂ) (T : Scan F ι) (H : Scan F κ)
local notation "aP" => (primary T)
local notation "bP" => (primary H)
variable (j : ℕ) (X : Op ι) (Y : Op κ)

/-- Move a left action across the inner product and collect the right factors (eq:wordtransfer). -/
lemma pull (Z : Op (ι × κ)) {D : Op ι} (h : 0 ≤ D) (B : Op κ) :
    ip U (((BR).op Y * ((AL).op D * (BR).op B) * Z) *ᵥ V) =
    ip ((AL).op D *ᵥ U) (((BR).op (Y*B)*Z) *ᵥ V) := by
  rw [ip_adj,((AL).positive h).posSemidef.isHermitian.eq,mulVec_mulVec,map_mul,
    ← Matrix.mul_assoc _ ((AL).op D) _,← (Actor.apart D Y).eq]
  simp only [Matrix.mul_assoc]

/-- Expand the cross term with one more agreement factor (eq:wordtransfer). -/
theorem step_cross :
    ip U (((BR).op Y * K T H^(j+1) * (AL).op X) *ᵥ V) =
    (Pts).E (fun z => ∑ a, ip ((AL).op (aP z a) *ᵥ U)
      (((BR).op (Y*bP z a)*K T H^j*(AL).op X) *ᵥ V)) := by
  rw [pow_succ',← Matrix.mul_assoc,Matrix.mul_assoc _ (K T H^j)]
  generalize K T H^j = W
  rw [K_eq]
  simp only [← m_left,← m_right,Matrix.mul_sum,Matrix.sum_mul,m_ip,sum_mulVec,ip_sum_r]
  refine Draw.cong _ fun z => sum_congr rfl fun a _ => ?_
  rw [primary,primary,pull U V Y _ (mean_pos T z a),← Matrix.mul_assoc]

/-- Bound the word cross term by the sum of the two iterated costs (eq:wordtransfer). -/
theorem word_cross (p : 0 ≤ X) :
    2*ip U (((BR).op Y * K T H^j * (AL).op X) *ᵥ V) ≤
    pair U (repeatL T j X) 1 + pair V X (repeatL H j (Yᴴ*Y)) := by
  induction j generalizing U Y with
  | zero =>
    rw [pow_zero,Matrix.mul_one,rep_zero,rep_zero]
    exact at_zero U V p Y
  | succ j ih =>
    rw [step_left,step_right,step_cross,← Draw.add,← Draw.scale]
    refine Draw.mono _ fun z => ?_
    rw [Finset.mul_sum,← sum_add_distrib]
    exact sum_le_sum fun a _ => ih _ _

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costenergy.tex eq:wordtransfer. Cauchy on the two
words after inserting both success and residual effects. -/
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
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
variable (U V : ι × κ → ℂ) (T : Scan F ι) (H : Scan F κ)
open Real
variable (j : ℕ) (X : Op ι) (Y : Op κ)

/-- Cross term of the two weighted words (eq:wordtransfer). -/
def crossTerm := ip v (((BR).op Y * K T H^j * (AL).op X) *ᵥ v)

/-- Squared distance of the two weighted words (eq:wordtransfer). -/
def distance := pair v (repeatL T j X) Y + pair v X (repeatL H j Y) -
    2*crossTerm v T H j X Y
variable {X Y}

/-- Scale the cross term to obtain a family of quadratic bounds (eq:wordtransfer). -/
lemma cross_aux (p : 0 ≤ X) (q : 0 ≤ Y) (t : ℝ) :
    2*(t*crossTerm v T H j X Y) ≤
    t^2*pair v (repeatL T j X) Y + pair v X (repeatL H j Y) := by
  have g := word_cross (t • ((BR).op (root q) *ᵥ v)) v T H j X (root q) p
  rw [ip_smul_l,ip_adj,((BR).positive (root_pos q)).posSemidef.isHermitian.eq,
    mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,root_sq,
    pair_scale,right_factor,root_star,root_sq] at g
  exact g

/-- The weighted word distance is nonnegative (eq:wordtransfer). -/
theorem distance_nn (p : 0 ≤ X) (q : 0 ≤ Y) : 0 ≤ distance v T H j X Y := by
  rw [distance,sub_nonneg]
  simpa only [one_pow,one_mul] using cross_aux v T H j p q 1

/-- Bound the cross term by the geometric mean of the two costs (eq:wordtransfer). -/
theorem cross_bound (p : 0 ≤ X) (q : 0 ≤ Y) :
    crossTerm v T H j X Y ≤ √(pair v (repeatL T j X) Y) * √(pair v X (repeatL H j Y)) := by
  rw [← sqrt_mul (pair_nn v (rep_pos _ _ _ p) q)]
  apply le_sqrt_of_sq_le
  have a : discrim (pair v (repeatL T j X) Y) (-2*crossTerm v T H j X Y)
      (pair v X (repeatL H j Y)) ≤ 0 := by
    exact discrim_le_zero fun t => by linarith only [cross_aux v T H j p q t]
  unfold discrim at a
  linarith only [a]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costramp.tex, costgrove.tex. Retain the product
of means for the successful prediction and discard the other branches. -/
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
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))
variable (j : ℕ) (a : A)
local notation "M₀" => (prediction S f a)

omit [Fintype A] in
/-- Insert the matching prediction into a positive mean sandwich (sec:ramp). -/
lemma predict_insert {X : Op ι} (h : 0 ≤ X) :
    M₀*X*M₀ ≤ L S X := by
  refine (weighted_jensen (Pts) (matchAt S f a)
    (fun z => mean_star S z (f a z)) h).trans ?_
  refine m_mono _ fun z => ?_
  exact single_le_sum (f:=fun i => (S.M z).E i * X * (S.M z).E i)
    (fun i _ => self_nn h (mean_star S z i)) (mem_univ (f a z))

/-- Repeated prediction sandwiches are bounded by the iterated mean channel (sec:ramp). -/
lemma repeated_insert :
    M₀^j*m.N*M₀^j ≤ repeatL S j m.N := by
  induction j with
  | zero => rw [pow_zero,Matrix.one_mul,Matrix.mul_one,rep_zero]
  | succ j ih =>
    rw [next]
    have g := predict_insert (S:=S) (f:=f) a (rep_pos S j _ m.N_pos)
    refine le_trans ?_ (le_trans (sandwich_le ih
      (prediction_pos S f a).posSemidef.isHermitian.eq) g)
    rw [pow_succ']
    conv_lhs => rhs; rw [← pow_succ',pow_succ]
    simp only [Matrix.mul_assoc,le_refl]

/-- The iterated residual costs at most a linear multiple of prediction failure (sec:ramp). -/
theorem survival (pos : 0 < j) :
    repeatL S j m.W ≤ (1+2*(j:ℝ)) • missLabel S f a := by
  have c : M₀^j*m.W*M₀^j ≤ missLabel S f a := by
    cases j with
    | zero => omega
    | succ k => exact full_compression k m a
  have b := power_loss (prediction_pos S f a) (j+j)
  rw [pow_add,Nat.cast_add] at b
  rw [Player.W,rep_sub]
  refine (sub_le_sub (rep_le S j) (repeated_insert m j a)).trans ?_
  rw [Player.W,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at c
  rw [two_mul,add_smul,one_smul]
  unfold missLabel at c ⊢
  refine (le_of_eq ?_).trans (add_le_add c b)
  abel

/-- Evaluate the surviving residual against the successful labels (sec:ramp). -/
theorem survive_cost (pos : 0 < j) :
    pair v m.good (repeatL R j n.W) ≤ (1+2*(j:ℝ))*badPred v m R := by
  rw [Player.good,pair_sum_l,badPred,Finset.mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [← pair_smul_r]
  exact pair_le_r v (m.success_pos g) (survival n j g pos)

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costramp.tex, final paragraph. The squared distance
is positive and bilinear in the two effects after word reversal. -/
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
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
open Real
variable (j : ℕ)
local notation "Dⱼ" => (distance v S R j)
variable (X D : Op ι) (Y E : Op κ)

/-- Weighted word distance preserves differences of left weights (sec:ramp). -/
lemma distance_sub_l :
    Dⱼ (X-D) Y = Dⱼ X Y - Dⱼ D Y := by
  simp only [distance,rep_sub,pair_sub_l,crossTerm,map_sub,Matrix.mul_sub,
    sub_mulVec,ip_sub_r]
  ring

/-- Weighted word distance preserves differences of right weights (sec:ramp). -/
lemma distance_sub_r :
    Dⱼ X (Y-E) = Dⱼ X Y - Dⱼ X E := by
  simp only [distance,rep_sub,pair_sub_r,crossTerm,map_sub,Matrix.sub_mul,
    sub_mulVec,ip_sub_r]
  ring

/-- Word distance is monotone in a positive left weight (sec:ramp). -/
lemma distance_left {X D : Op ι} {Y : Op κ} (h : X ≤ D) (p : 0 ≤ Y) :
    Dⱼ X Y ≤ Dⱼ D Y := by
  rw [← sub_nonneg,← distance_sub_l]
  exact distance_nn v S R j (sub_nonneg.mpr h) p

/-- Word distance is monotone in a positive right weight (sec:ramp). -/
lemma distance_right {X : Op ι} {Y E : Op κ} (p : 0 ≤ X) (h : Y ≤ E) :
    Dⱼ X Y ≤ Dⱼ X E := by
  rw [← sub_nonneg,← distance_sub_r]
  exact distance_nn v S R j p (sub_nonneg.mpr h)

/-- The two success and residual distances share one unweighted distance budget (sec:ramp). -/
theorem paired_distance :
    Dⱼ m.good n.W + Dⱼ m.W n.good ≤ Dⱼ 1 1 := by
  have b := (distance_right (S:=S) (R:=R) v j m.good_pos n.W_le)
  have c := (distance_left (S:=S) (R:=R) v j m.W_failure n.good_pos).trans
    (distance_right (S:=S) (R:=R) v j m.failure_pos n.good_le)
  rw [Player.failure,distance_sub_l] at c
  linarith only [b,c]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costenergy.tex eq:wordtransfer, costramp.tex.
The two root transfers share the discrepancy on the two orientations. -/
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
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
open Real
variable (j : ℕ)
local notation "Dⱼ" => (distance v S R j)

/-- The squared gap between the root costs is bounded by word distance (eq:wordtransfer). -/
lemma cross_gap {X : Op ι} {Y : Op κ} (h : 0 ≤ X) (k : 0 ≤ Y) :
    (√(pair v (repeatL S j X) Y)-√(pair v X (repeatL R j Y)))^2 ≤ Dⱼ X Y := by
  rw [sub_sq,sq_sqrt (pair_nn v (rep_pos _ _ _ h) k),
    sq_sqrt (pair_nn v h (rep_pos _ _ _ k)),distance]
  linarith only [cross_bound v S R j h k]

/-- Mean successful mass after j applications of the principal channel (eq:wordtransfer). -/
def survived :=
  (pair v (repeatL S j m.good) n.W + pair v m.W (repeatL R j n.good))/2

/-- Transfer residual survival across players with a common discrepancy cost (eq:wordtransfer). -/
theorem word_transfer (hj : 0 < j) :
    survived v m n j ≤
    (√(Dⱼ 1 1/2) + √((1+2*(j:ℝ))*err₂ v m n))^2 := by
  have a := cross_gap (S:=S) (R:=R) v j m.good_pos n.W_pos
  have b := cross_gap (S:=S) (R:=R) v j m.W_pos n.good_pos
  have c := survive_cost v m n j hj
  have d := survive_cost (reverse v) n m j hj
  rw [flip_pair] at d
  have k := root_two
    (distance_nn v S R j m.good_pos n.W_pos)
    (pair_nn v m.good_pos (rep_pos R j _ n.W_pos))
    (distance_nn v S R j m.W_pos n.good_pos)
    (pair_nn v (rep_pos S j _ m.W_pos) n.good_pos)
  have l : √(pair v (repeatL S j m.good) n.W) ≤
      √(Dⱼ m.good n.W)+√(pair v m.good (repeatL R j n.W)) :=
    sub_le_iff_le_add.mp (le_sqrt_of_sq_le a)
  have r : √(pair v m.W (repeatL R j n.good)) ≤
      √(Dⱼ m.W n.good)+√(pair v (repeatL S j m.W) n.good) := by
    rw [← sub_le_iff_le_add]
    apply le_sqrt_of_sq_le
    rwa [sub_sq_comm]
  refine (sqrt_le_iff.mp (le_trans ?_ (k.trans ?_))).2
  · exact sqrt_le_sqrt (div_le_div_of_nonneg_right
      (add_le_add (sqrt_le_iff.mp l).2 (sqrt_le_iff.mp r).2) (by norm_num))
  · refine add_le_add (sqrt_le_sqrt (div_le_div_of_nonneg_right
      (paired_distance v m n j) (by norm_num))) (sqrt_le_sqrt ?_)
    rw [err₂]
    linarith only [c,d]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costbatch.tex, principal survival. Account for
all the lost mass in the initial state, averaged over orientations. -/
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
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
variable (j : ℕ)
local notation "Dⱼ" => (distance v (S₁) (S₂) j)
local notation "p₂" => (e.rawP M N v)

/-- Mean surviving mass after a fixed word length (sec:ramp). -/
def volume :=
  (pair v (repeatL (S₁) j 1) 1 + pair v 1 (repeatL (S₂) j 1))/2

/-- Mass lost by that length (sec:ramp). -/
def lost := N₂ v - volume v (e:=e) M N j

/-- Unused part of the linear upper bound on lost mass (sec:ramp). -/
def slack := (j:ℝ)*p₂ - lost v (e:=e) M N j

/-- Loss at length one is the average input variance (sec:ramp). -/
lemma loss_one : lost v (e:=e) M N 1 = vBar v e M N := by
  have l : inputV v (S₁) = pair v V₁ 1 := (left_form v V₁).symm
  have r : inputV (reverse v) (S₂) = pair v 1 V₂ := (right_form v V₂).symm
  simp only [lost,volume,repeatL,Function.iterate_one,L_one,pair_sub_l,pair_sub_r,
    pair_one,vBar,l,r]
  ring

/-- Bound the loss of a power of the joint agreement by length times point loss (sec:ramp). -/
lemma K_cost :
    N₂ v - ip v (K (S₁) (S₂)^j *ᵥ v) ≤ (j:ℝ)*p₂ := by
  have a := to_forms (power_loss (K_pos (S₁) (S₂)) j) v
  rw [sub_mulVec,one_mulVec,ip_sub_r,ip_self,smul_mulVec,ip_smul_r] at a
  rw [← primary_score]
  exact a

/-- Half the unweighted word distance fits in the unused mass budget (sec:ramp). -/
theorem distance_cap : Dⱼ 1 1/2 ≤ slack v (e:=e) M N j := by
  rw [slack,lost,volume,distance,crossTerm,map_one,map_one,Matrix.one_mul,Matrix.mul_one]
  linarith only [K_cost v (e:=e) M N j]

/-- The unused mass budget is nonnegative (sec:ramp). -/
lemma slack_nn : 0 ≤ slack v (e:=e) M N j :=
  le_trans (div_nonneg (distance_nn v (S₁) (S₂) j zero_le_one zero_le_one) (by norm_num))
    (distance_cap v M N j)

/-- Bound survival by the length-dependent slack and prediction cost (sec:ramp). -/
theorem transfer_price (hj : 0 < j) :
    survived v m n j ≤
    (√(slack v (e:=e) M N j) + √((1+2*(j:ℝ))*err₂ v m n))^2 := by
  exact (word_transfer v m n j hj).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add (sqrt_le_sqrt (distance_cap v M N j)) le_rfl) _)

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costrest.tex, costenergy.tex eq:resenergy. The
directional variance pays for using a common right action at a point. -/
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
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

/-- Energy of the mean pinching on the real space of Hermitian matrices (eq:resenergy). -/
def energy (X : Op ι) := tr (X*X) - tr (X*D S X)
variable {Y : Matrix κ ι ℂ} (p : Polar Y)

omit [DecidableEq κ] in
/-- Use the common opposite action and pay for the directional variance (eq:resenergy). -/
lemma common_energy (V : Point F → F → Op κ) (h : ∀ z a, (V z a)ᴴ = V z a) :
    energy S p.X ≤ tr (C₁*(Yᴴ*Y)) +
      (Pts).E (fun z => ∑ a, sqF (Y*(S.M z).E a - V z a*Y)) := by
  have d : tr (p.X*L S p.X) ≤ tr (p.X*D S p.X) :=
    bound_right (compare_channels S _ p.pos) p.pos
  have g : tr (L S 1*(Yᴴ*Y)) - tr (p.X*L S p.X) ≤
      (Pts).E (fun z => ∑ a, sqF (Y*(S.M z).E a - V z a*Y)) := by
    simp only [L,← m_right,← m_left,mixed_trace,Matrix.sum_mul,Matrix.mul_sum,
      tr_sum,← Draw.sub,← sum_sub_distrib]
    refine Draw.mono _ fun z => sum_le_sum fun a _ => ?_
    have q := p.right_energy (mean_star S z a) (h z a)
    rw [effect_square Y (mean_star S z a)] at q
    simpa only [Matrix.mul_assoc] using q
  rw [L_one,Matrix.sub_mul,Matrix.one_mul,tr_sub] at g
  rw [energy,p.gram]
  linarith only [g,d]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costrest.tex, compressed action with the Grove W.
Use the coefficient matrix after applying the opposite square root. -/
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
open Real
local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)

/-- Transpose the opposite action compressed by the residual square root (sec:inspect). -/
def shift (Y : Op κ) := (RW*Y*RW)ᵀ

omit [DecidableEq ι] in
/-- Compressed transpose preserves Hermitian symmetry (sec:inspect). -/
lemma shift_star {Y : Op κ} (h : Yᴴ = Y) : (shift n Y)ᴴ = shift n Y := by
  have a : (RW*Y*RW)ᴴ = RW*Y*RW := by
    rw [conjTranspose_mul,conjTranspose_mul,root_star,h,Matrix.mul_assoc]
  exact congrArg Matrix.transpose a

/-- Right action on a vector multiplies its coefficient matrix by the transpose (sec:inspect). -/
lemma rect_right (Y : Op κ) : rect ((BR).op Y *ᵥ v) = rect v * Yᵀ := by
  change rect (((1:Op ι) ⊗ₖ Y) *ᵥ v) = _
  rw [rect_mul,Matrix.one_mul]

/-- Left action on a vector multiplies its coefficient matrix on the left (sec:inspect). -/
lemma rect_left (X : Op ι) : rect ((AL).op X *ᵥ v) = X * rect v := by
  change rect ((X ⊗ₖ (1:Op κ)) *ᵥ v) = _
  rw [rect_mul,transpose_one,Matrix.mul_one]

/-- Difference of the two players' lifted actions on the input (sec:inspect). -/
def defect (X : Op ι) (Y : Op κ) := ((AL).op X - (BR).op Y) *ᵥ v

/-- Correction from the retained part of the opposite effect (sec:inspect). -/
def extra (Y : Op κ) := (BR).op (RW*Y*n.N) *ᵥ v

/-- Split the compressed action error into the weighted difference and correction (sec:inspect). -/
lemma split_shift {X : Op ι} {Y : Op κ} (e : Xᴴ = X) (h : Yᴴ = Y) :
    sqF (YT*X-shift n Y*YT) =
      N₂ ((BR).op RW *ᵥ defect v X Y + extra v n Y) := by
  rw [← adj,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    shift_star n h,e]
  let u := (BR).op RW *ᵥ v
  have a : rect v*RWᵀ = rect u := (rect_right v _).symm
  rw [a,conjTranspose_conjTranspose,shift,← rect_right,← rect_left,← rect_sub,rect_sq]
  apply congrArg
  have g : RW*Y*n.W = RW*Y-RW*Y*n.N := by
    change RW*Y*(1-n.N) = _
    rw [Matrix.mul_sub,Matrix.mul_one]
  unfold u defect extra
  rw [mulVec_mulVec,(Actor.apart X RW).eq,mulVec_mulVec,← map_mul,
    Matrix.mul_assoc _ RW RW,root_sq,g,map_sub,
    sub_mulVec,sub_mulVec,mulVec_sub,mulVec_mulVec,mulVec_mulVec,← map_mul]
  abel

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex, costrest.tex. Exact mean-square
cost of the second summand for the compressed action. -/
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
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))
open Real
local notation "RW" => (root n.W_pos)

/-- Compute a squared right action by pairing with its Gram operator (sec:grove). -/
lemma right_sq (Y : Op κ) :
    N₂ ((BR).op Y *ᵥ v) = pair v 1 (Bridge.gram Y) := by
  change N₂ (((1:Op ι) ⊗ₖ Y) *ᵥ v) = _
  rw [sq_factor,Bridge.gram,conjTranspose_one,Matrix.mul_one]

/-- The residual square root is contractive (sec:grove). -/
lemma root_drop : N₂ ((BR).op RW *ᵥ v) ≤ N₂ v := by
  rw [right_sq,Bridge.gram,root_star,root_sq]
  exact (pair_le_r v zero_le_one n.W_le).trans_eq (pair_one v)

/-- Compute the squared norm of the correction by a local sandwich (sec:grove). -/
lemma extra_sq {Y : Op κ} (h : Yᴴ = Y) :
    N₂ (extra v n Y) = pair v 1 (n.N*(Y*n.W*Y)*n.N) := by
  rw [extra,right_sq,Bridge.gram,conjTranspose_mul,conjTranspose_mul,
    n.N_pos.posSemidef.isHermitian.eq,h,root_star]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc RW RW,root_sq]

/-- Sum the corrections to obtain the compressed action cost (sec:grove). -/
theorem extra_cost :
    (Pts).E (fun z => ∑ a, N₂ (extra v n ((R.M z).E a))) =
      pair v 1 n.compressed := by
  simp only [extra_sq v n (mean_star R _ _),Player.compressed,L,← m_left,← m_right,
    Matrix.mul_sum,Matrix.sum_mul,pair_mix_r,pair_sum_r,Draw.E]

/-- The compressed action cost is nonnegative (sec:grove). -/
lemma compressed_nn : 0 ≤ pair v 1 n.compressed := by
  rw [← extra_cost]
  exact Draw.nn _ fun z => sum_nonneg fun a _ => sq_nonnegative _

end Grove
end MIPStar.GapFormal.Dim17
end
