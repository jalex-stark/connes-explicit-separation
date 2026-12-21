import Connes.GapFormal.MeanLeakage
import Mathlib.Algebra.QuadraticDiscriminant

/-! Dinur/paper/costenergy.tex eq:wordtransfer. Repeated mean
sandwiching, including the empty word. -/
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
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

section
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (j : ℕ) (X Y : Op ι)

/-- Iterate the mean measurement channel for a word of length j. -/
def repeatL := (L S)^[j] X

/-- Peel the outer step of an iterate. -/
lemma next : repeatL S (j+1) X = L S (repeatL S j X) :=
  Function.iterate_succ_apply' _ _ _

/-- Peel the inner step of an iterate. -/
lemma prev : repeatL S (j+1) X = repeatL S j (L S X) :=
  Function.iterate_succ_apply _ _ _

/-- The empty word leaves the input unchanged. -/
lemma rep_zero : repeatL S 0 X = X := rfl

/-- Repeated measurement preserves sums. -/
lemma rep_add : repeatL S j (X+Y) = repeatL S j X+repeatL S j Y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [next,next,next,ih,L_add]

/-- Repeated measurement preserves differences. -/
lemma rep_sub : repeatL S j (X-Y) = repeatL S j X-repeatL S j Y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [next,next,next,ih,L_sub]

/-- Transfer the entire iterate across the trace pairing. -/
lemma rep_trace : tr (repeatL S j X * Y) = tr (X * repeatL S j Y) := by
  induction j generalizing Y with
  | zero => rfl
  | succ j ih => rw [next,L_trace,ih,prev]

/-- Repeated measurement preserves positivity. -/
lemma rep_pos (h : 0 ≤ X) : 0 ≤ repeatL S j X := by
  induction j with
  | zero => exact h
  | succ j ih => rw [next]; exact L_pos S _ ih

/-- Repeated measurement preserves order. -/
lemma rep_mono {X Y : Op ι} (h : X ≤ Y) : repeatL S j X ≤ repeatL S j Y := by
  induction j with
  | zero => exact h
  | succ j ih => rw [next,next]; exact L_mono S ih

/-- An iterate sends the identity below itself. -/
lemma rep_le : repeatL S j 1 ≤ 1 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [next]; exact (L_mono S ih).trans (L_upper _)

end

/-! Dinur/paper/costenergy.tex eq:wordtransfer and costgrove.tex.
Power bounds without strict positivity or a support hypothesis. -/
section
open BridgeLift

variable {X : Op ι} (h : 0 ≤ X) (k : X ≤ 1) (j : ℕ)

include h in
/-- Bound the loss of a power of a positive contraction by the length times its loss. -/
theorem power_loss : 1-X^j ≤ (j:ℝ) • (1-X) := by
  have a : fc h (1-id^j) ≤ fc h ((j:ℝ) • (1-id)) := by
    refine fc_le h fun i => ?_
    change 1-(eig h i)^j ≤ (j:ℝ)*(1-eig h i)
    have g := one_add_mul_le_pow (show -2 ≤ eig h i-1 by linarith [eig_nonneg h i]) j
    rw [show 1+(eig h i-1) = eig h i by ring] at g
    linarith
  rwa [map_sub,map_one,map_pow,fc_id,map_smul,map_sub,map_one,fc_id] at a

include h k in
/-- Bound a powered sandwich of the one-step loss product. -/
lemma power_sandwich : X^j*((1-X)*X)*X^j ≤ 1-X := by
  have a : fc h (id^j*((1-id)*id)*id^j) ≤ fc h (1-id) := by
    refine fc_le h fun i => ?_
    let x := eig h i
    change x^j*((1-x)*x)*x^j ≤ 1-x
    have p : 0 ≤ x := eig_nonneg h _
    have q : x ≤ 1 := spectrum_upper h k _
    calc
      _ = (1-x)*x^(j+1+j) := by rw [pow_add,pow_succ]; ring
      _ ≤ _ := mul_le_of_le_one_right (sub_nonneg.mpr q) (pow_le_one₀ p q)
  simpa only [map_mul,map_pow,map_sub,map_one,fc_id] using a

variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
  (m : Player S f) (a : A)
local notation "M₀" => (prediction S f a)

omit [Fintype A] in
/-- Every power of a prediction effect is Hermitian. -/
lemma power_herm : (M₀^j)ᴴ = M₀^j := by
  rw [conjTranspose_pow,(prediction_pos S f a).posSemidef.isHermitian.eq]

/-- Bound the residual between nonempty prediction powers by label failure. -/
theorem full_compression :
    M₀^(j+1)*m.W*M₀^(j+1) ≤ missLabel S f a := by
  have t := sandwich_le (m.compression a) (power_herm (S:=S) (f:=f) j a)
  refine le_trans ?_ (t.trans (power_sandwich (prediction_pos S f a) (prediction_cap S f a) j))
  rw [pow_succ]
  conv_lhs => rhs; rw [← pow_succ,pow_succ']
  simp only [Matrix.mul_assoc,le_refl]

end

/-! Agreement is the
common cross term of words in opposite orders. -/
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

section
variable (U V : ι × κ → ℂ) (T : Scan F ι) (H : Scan F κ)
local notation "aP" => (primary T)
local notation "bP" => (primary H)

/-- Single-step agreement on the actual product space. -/
def K := valueOp ((AL).reader T) (primary ((BR).reader H))

/-- The joint agreement operator is positive. -/
lemma K_pos : 0 ≤ K T H := main_pos _ _ (Actor.opposed _ _ _ _ Actor.apart)
/-- The joint agreement operator is at most the identity. -/
lemma K_le : K T H ≤ 1 := main_le _ _ (Actor.opposed _ _ _ _ Actor.apart)

/-- Expand joint agreement by point and letter. -/
lemma K_eq :
    K T H = mix (Pts).w (fun z => ∑ a, (AL).op (aP z a) * (BR).op (bP z a)) := by
  simp only [K,valueOp,Actor.mean_op,primary]

/-- A left action alone pairs with identity on the right. -/
lemma bare_left (X : Op ι) :
    ip v ((AL).op X *ᵥ v) = pair v X 1 := rfl

/-- Transfer a right factor to its Gram operator in the pairing. -/
lemma right_factor (X : Op ι) (Y : Op κ) :
    pair ((BR).op Y *ᵥ v) X 1 = pair v X (Yᴴ*Y) := by
  change pair (((1:Op ι) ⊗ₖ Y) *ᵥ v) _ _ = _
  rw [pair_factor,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one]

/-- Transfer a Hermitian left factor into a sandwich in the pairing. -/
lemma left_factor (X D : Op ι) (h : Dᴴ = D) :
    pair ((AL).op D *ᵥ v) X 1 = pair v (D*X*D) 1 := by
  change pair ((D ⊗ₖ (1:Op κ)) *ᵥ v) _ _ = _
  rw [pair_factor,conjTranspose_one,Matrix.one_mul,Matrix.one_mul,h]

/-- Prove the two-vector cross term bound for the empty word. -/
lemma at_zero {X : Op ι} (p : 0 ≤ X) (Y : Op κ) :
    2*ip U (((BR).op Y * (AL).op X) *ᵥ V) ≤ pair U X 1 + pair V X (Yᴴ*Y) := by
  let w := (BR).op Y *ᵥ V
  have a := ip_pos ((AL).positive p) (U-w)
  have e : ip w ((AL).op X *ᵥ U) = ip U ((AL).op X *ᵥ w) := by
    rw [ip_sym,ip_adj,((AL).positive p).posSemidef.isHermitian.eq]
  rw [mulVec_sub,ip_sub_l,ip_sub_r,ip_sub_r,e,bare_left,bare_left,right_factor] at a
  rw [← (Actor.apart X Y).eq,← mulVec_mulVec]
  linarith only [a]

/-! The two norm
terms depend on a single iterate of the local channel each. -/
section
variable (j : ℕ) (X : Op ι) (Y : Op κ)

section

/-- View the iterated mean channel as a real linear map. -/
def repLin : Op ι →ₗ[ℝ] Op ι where
  toFun := repeatL T j
  map_add' := rep_add T j
  map_smul' := by
    intro c x
    change repeatL T j (c • x) = c • repeatL T j x
    induction j with
    | zero => rfl
    | succ j ih => rw [next,next,ih,L_scale]

/-- Expand the iterated Gram operator by appending one measurement. -/
theorem rep_conj :
    repeatL H (j+1) (Yᴴ*Y) =
    mix (Pts).w (fun z => ∑ a,
      repeatL H j ((Y*bP z a)ᴴ*(Y*bP z a))) := by
  rw [prev]
  change repLin H j (L H (Yᴴ*Y)) = mix _ (fun z => ∑ a,
    repLin H j ((Y*bP z a)ᴴ*(Y*bP z a)))
  simp only [L,mix,map_sum,map_smul,conjTranspose_mul,primary,mean_star,Matrix.mul_assoc]

/-- Open the next left iterate on a vector. -/
theorem step_left :
    pair v (repeatL T (j+1) X) 1 =
    (Pts).E (fun z => ∑ a, pair ((AL).op (aP z a) *ᵥ v) (repeatL T j X) 1) := by
  rw [next]
  simp only [primary,left_factor v _ _ (mean_star T _ _),L,pair_mix_l,pair_sum_l,Draw.E]

omit [DecidableEq ι] in
/-- Open the next right iterate with its accumulated factor. -/
theorem step_right :
    pair v X (repeatL H (j+1) (Yᴴ*Y)) =
    (Pts).E (fun z => ∑ a, pair v X
      (repeatL H j ((Y*bP z a)ᴴ*(Y*bP z a)))) := by
  rw [rep_conj]
  simp only [pair_mix_r,pair_sum_r,Draw.E]

end

/-! Iterate Cauchy
jointly with the remote factor. The factors are read in reverse order
on the two sides, so the cross term is exactly K raised to j. -/

/-- Move a left action across the inner product and collect the right factors. -/
lemma pull (Z : Op (ι × κ)) {D : Op ι} (h : 0 ≤ D) (B : Op κ) :
    ip U (((BR).op Y * ((AL).op D * (BR).op B) * Z) *ᵥ V) =
    ip ((AL).op D *ᵥ U) (((BR).op (Y*B)*Z) *ᵥ V) := by
  rw [ip_adj,((AL).positive h).posSemidef.isHermitian.eq,mulVec_mulVec,map_mul,
    ← Matrix.mul_assoc _ ((AL).op D) _,← (Actor.apart D Y).eq]
  simp only [Matrix.mul_assoc]

/-- Expand the cross term with one more agreement factor. -/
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

/-- Bound the word cross term by the sum of the two iterated costs. -/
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

end

/-! Cauchy on the two
words after inserting both success and residual effects. -/
open Real

variable (j : ℕ) (X : Op ι) (Y : Op κ)

/-- Cross term of the two weighted words. -/
def crossTerm := ip v (((BR).op Y * K T H^j * (AL).op X) *ᵥ v)

/-- Squared distance of the two weighted words. -/
def distance := pair v (repeatL T j X) Y + pair v X (repeatL H j Y) -
    2*crossTerm v T H j X Y

variable {X Y}

/-- Scale the cross term to obtain a family of quadratic bounds. -/
lemma cross_aux (p : 0 ≤ X) (q : 0 ≤ Y) (t : ℝ) :
    2*(t*crossTerm v T H j X Y) ≤
    t^2*pair v (repeatL T j X) Y + pair v X (repeatL H j Y) := by
  have g := word_cross (t • ((BR).op (root q) *ᵥ v)) v T H j X (root q) p
  rw [ip_smul_l,ip_adj,((BR).positive (root_pos q)).posSemidef.isHermitian.eq,
    mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,root_sq,
    pair_scale,right_factor,root_star,root_sq] at g
  exact g

/-- The weighted word distance is nonnegative. -/
theorem distance_nn (p : 0 ≤ X) (q : 0 ≤ Y) : 0 ≤ distance v T H j X Y := by
  rw [distance,sub_nonneg]
  simpa only [one_pow,one_mul] using cross_aux v T H j p q 1

/-- Bound the cross term by the geometric mean of the two costs. -/
theorem cross_bound (p : 0 ≤ X) (q : 0 ≤ Y) :
    crossTerm v T H j X Y ≤ √(pair v (repeatL T j X) Y) * √(pair v X (repeatL H j Y)) := by
  rw [← sqrt_mul (pair_nn v (rep_pos _ _ _ p) q)]
  apply le_sqrt_of_sq_le
  have a : discrim (pair v (repeatL T j X) Y) (-2*crossTerm v T H j X Y)
      (pair v X (repeatL H j Y)) ≤ 0 := by
    exact discrim_le_zero fun t => by linarith only [cross_aux v T H j p q t]
  unfold discrim at a
  linarith only [a]

end

/-! Dinur/paper/costramp.tex, costgrove.tex. Retain the product
of means for the successful prediction and discard the other branches (sec:ramp). -/
section
variable (j : ℕ) (a : A)
local notation "M₀" => (prediction S f a)

omit [Fintype A] in
/-- Insert the matching prediction into a positive mean sandwich. -/
lemma predict_insert {X : Op ι} (h : 0 ≤ X) :
    M₀*X*M₀ ≤ L S X := by
  refine (weighted_jensen (Pts) (matchAt S f a)
    (fun z => mean_star S z (f a z)) h).trans ?_
  refine m_mono _ fun z => ?_
  exact single_le_sum (f:=fun i => (S.M z).E i * X * (S.M z).E i)
    (fun i _ => self_nn h (mean_star S z i)) (mem_univ (f a z))

/-- Repeated prediction sandwiches are bounded by the iterated mean channel. -/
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

/-- The iterated residual costs at most a linear multiple of prediction failure. -/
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

/-- Evaluate the surviving residual against the successful labels. -/
theorem survive_cost (pos : 0 < j) :
    pair v m.good (repeatL R j n.W) ≤ (1+2*(j:ℝ))*badPred v m R := by
  rw [Player.good,pair_sum_l,badPred,Finset.mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [← pair_smul_r]
  exact pair_le_r v (m.success_pos g) (survival n j g pos)

end

/-! Dinur/paper/costramp.tex, final paragraph. The squared distance
is positive and bilinear in the two effects after word reversal (sec:ramp). -/
open Real

variable (j : ℕ)
local notation "Dⱼ" => (distance v S R j)

section
variable (X D : Op ι) (Y E : Op κ)

/-- Weighted word distance preserves differences of left weights. -/
lemma distance_sub_l :
    Dⱼ (X-D) Y = Dⱼ X Y - Dⱼ D Y := by
  simp only [distance,rep_sub,pair_sub_l,crossTerm,map_sub,Matrix.mul_sub,
    sub_mulVec,ip_sub_r]
  ring

/-- Weighted word distance preserves differences of right weights. -/
lemma distance_sub_r :
    Dⱼ X (Y-E) = Dⱼ X Y - Dⱼ X E := by
  simp only [distance,rep_sub,pair_sub_r,crossTerm,map_sub,Matrix.sub_mul,
    sub_mulVec,ip_sub_r]
  ring

/-- Word distance is monotone in a positive left weight. -/
lemma distance_left {X D : Op ι} {Y : Op κ} (h : X ≤ D) (p : 0 ≤ Y) :
    Dⱼ X Y ≤ Dⱼ D Y := by
  rw [← sub_nonneg,← distance_sub_l]
  exact distance_nn v S R j (sub_nonneg.mpr h) p

/-- Word distance is monotone in a positive right weight. -/
lemma distance_right {X : Op ι} {Y E : Op κ} (p : 0 ≤ X) (h : Y ≤ E) :
    Dⱼ X Y ≤ Dⱼ X E := by
  rw [← sub_nonneg,← distance_sub_r]
  exact distance_nn v S R j p (sub_nonneg.mpr h)

/-- The two success and residual distances share one unweighted distance budget. -/
theorem paired_distance :
    Dⱼ m.good n.W + Dⱼ m.W n.good ≤ Dⱼ 1 1 := by
  have b := (distance_right (S:=S) (R:=R) v j m.good_pos n.W_le)
  have c := (distance_left (S:=S) (R:=R) v j m.W_failure n.good_pos).trans
    (distance_right (S:=S) (R:=R) v j m.failure_pos n.good_le)
  rw [Player.failure,distance_sub_l] at c
  linarith only [b,c]

end

/-! Dinur/paper/costenergy.tex eq:wordtransfer, costramp.tex.
The two root transfers share the discrepancy on the two orientations. -/

/-- The squared gap between the root costs is bounded by word distance. -/
lemma cross_gap {X : Op ι} {Y : Op κ} (h : 0 ≤ X) (k : 0 ≤ Y) :
    (√(pair v (repeatL S j X) Y)-√(pair v X (repeatL R j Y)))^2 ≤ Dⱼ X Y := by
  rw [sub_sq,sq_sqrt (pair_nn v (rep_pos _ _ _ h) k),
    sq_sqrt (pair_nn v h (rep_pos _ _ _ k)),distance]
  linarith only [cross_bound v S R j h k]

/-- Mean successful mass after j applications of the principal channel. -/
def survived :=
  (pair v (repeatL S j m.good) n.W + pair v m.W (repeatL R j n.good))/2

/-- Transfer residual survival across players with a common discrepancy cost. -/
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
end MIPStar.GapFormal.ScalePrice
