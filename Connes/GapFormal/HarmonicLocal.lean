import Connes.GapFormal.HarmonicSylvester

/-! costblock.tex eq:embedded. The exact saving from the positive
action equals the embedded correlation. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

/-- Compute the reduction in effort using the Sylvester equation. -/
lemma refund_eq (k : Exact Q (eig a)) {M : Op ι} (p : 0 ≤ M) :
    refund X M (reduce a Q M) = tr (X*M*X*reduce a Q M) := by
  let V := reduce a Q M
  have g : Vᴴ = V := (reduce_pos a Q p).posSemidef.isHermitian.eq
  have c := congrArg (fun Z : Op ι => tr (Z*V)) (sylvester a Q k M)
  change tr ((X*(X*V)+V*X*X)*V) = tr (((2:ℝ) • (X*M*X))*V) at c
  rw [Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul,cycle] at c
  change 2*tr (X*M*X*V) - sqF (X*V) = tr (X*M*X*V)
  rw [sqF,dot,conjTranspose_mul,g,a.posSemidef.isHermitian.eq]
  simp only [Matrix.mul_assoc] at c ⊢
  linarith only [c]

/-- Rearrange a filtered trace into a pairing of two weighted features. -/
lemma filter_pair (M : Op ι) (u : ℝ) :
    tr (X*M*X*(filterOp a Q u*M*filterOp a Q u)) =
      tr (image a Q u*M*image a Q u*M) := by
  rw [← Matrix.mul_assoc,cycle,image]
  simp only [← Matrix.mul_assoc,filter_comm]

/-- Express the reduction as an average of embedded correlations. -/
lemma embedded (k : Exact Q (eig a)) {M : Op ι} (p : 0 ≤ M) :
    refund X M (reduce a Q M) = Q.avg (fun u => tr (image a Q u*M*image a Q u*M)) := by
  rw [refund_eq a Q k p,reduce,Grid.avg,Matrix.mul_sum,tr_sum]
  exact sum_congr rfl fun i _ => by rw [Matrix.mul_smul,tr_smul,filter_pair]

/-- Bound least effort using the explicitly constructed common action. -/
lemma common_upper [Nonempty F] (S : Scan F ι) (k : Exact Q (eig a)) :
    2*least S X ≤ tr (X*X) - Q.avg (fun u => tr (image a Q u * L S (image a Q u))) := by
  refine le_trans (mul_le_mul_of_nonneg_left (least_le S X _ (valid a Q S k))
    (by norm_num : (0:ℝ) ≤ 2)) (le_of_eq ?_)
  simp only [effort_eq _ _ _ a.posSemidef.isHermitian.eq,embedded a Q k (mean_pos _ _ _),
    L_pair,Grid.draw,Grid.sum]

/-! costblock.tex eq:embed. Mixed and second moments of the feature map. -/

/-- Kernel of the weighted feature functions. -/
def kernel (x y : ℝ) := x*y*coeff x y
/-- Squared distance induced by the kernel. -/
def gap (x y : ℝ) := x^2 + y^2 - 2*kernel x y

/-- On the diagonal the kernel is the squared coordinate. -/
lemma kernel_diag (x : ℝ) : kernel x x = x^2 := by
  unfold kernel
  linarith only [coeff_eq x x]

/-- The kernel is at most the product of nonnegative coordinates. -/
lemma kernel_le {x y : ℝ} (h : 0 ≤ x) (g : 0 ≤ y) : kernel x y ≤ x*y := by
  apply mul_le_of_le_one_right (mul_nonneg h g)
  unfold coeff
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with a|a
  · rw [← a,div_zero]; norm_num
  rw [div_le_iff₀ a]
  linarith only [sq_nonneg (x-y)]

/-- Compute the mixed moment of weighted features. -/
lemma kernel_moment {x y : ℝ}
    (e : Q.avg (fun u => feature Q.scale x u * feature Q.scale y u) = coeff x y) :
    Q.avg (fun u => level Q x u * level Q y u) = kernel x y := by
  rw [kernel,← e,← Grid.mul]
  exact Grid.cong _ fun u => by simp only [level]; ring

/-- Each weighted feature preserves the squared coordinate on average. -/
lemma level_square (k : Exact Q (eig a)) (i : ι) :
    Q.avg (fun u => level Q (eig a i) u ^ 2) = (eig a i)^2 := by
  simp_rw [pow_two (level _ _ _)]
  exact (kernel_moment Q (k i i)).trans (kernel_diag _)

/-- The average operator square of the embedded images is the original square. -/
lemma image_square (k : Exact Q (eig a)) :
    (∑ j, Q.w j • (image a Q (Q.node j))^2) = X^2 := by
  have l : (∑ j, Q.w j • (fun i => level Q (eig a i) (Q.node j))^2) = (eig a)^2 := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
    exact level_square a Q k i
  simp_rw [image_eq,← map_pow,← map_smul]
  rw [← map_sum,l,map_pow,act_eig]

/-- Compute the weighted trace moment of the squared images. -/
lemma trace_moment (k : Exact Q (eig a)) (P : Op ι) :
    Q.avg (fun u => tr (P*(image a Q u)^2)) = tr (P*X^2) := by
  rw [Grid.trace]
  simp_rw [← Matrix.mul_smul,← Matrix.mul_sum,image_square a Q k]

/-! Compare images in two spectral bases. -/
section

/-- A shared rule reproducing both spectra and their cross terms. -/
structure Link : Prop where
  l : Exact Q (eig a)
  r : Exact Q (eig b)
  lr : ∀ i j, Q.avg (fun u =>
    feature Q.scale (eig a i) u * feature Q.scale (eig b j) u) = coeff (eig a i) (eig b j)

/-- Clear the denominator in the squared kernel distance. -/
lemma gap_eq (x y : ℝ) :
    (x^2+y^2)*gap x y = (x^2-y^2)^2 := by
  unfold gap kernel
  linarith only [congrArg (fun t : ℝ => x*y*t) (coeff_eq x y)]

/-- Bound the kernel distance by twice the squared coordinate difference. -/
lemma gap_cap (x y : ℝ) : gap x y ≤ 2*(x-y)^2 := by
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with e|e
  · have p : x = 0 := by nlinarith only [e,sq_nonneg y]
    have q : y = 0 := by nlinarith only [e,sq_nonneg x]
    simp [gap,p,q,kernel_diag]
  apply le_of_mul_le_mul_left _ e
  rw [gap_eq]
  linarith only [sq_nonneg ((x-y)^2)]

variable (k : Link a b Q) (T : Op ι)
include k

/-- Average the squared difference of two weighted features. -/
lemma dist (i j : ι) :
    Q.avg (fun u => (level Q (eig a i) u - level Q (eig b j) u)^2) =
    gap (eig a i) (eig b j) := by
  have e (x y : ℝ) : (x-y)^2 = x^2+y^2-2*(x*y) := by ring
  simp_rw [e,Grid.sub,Grid.add,Grid.mul,level_square a Q k.l,level_square b Q k.r,
    kernel_moment Q (k.lr i j)]
  rfl

/-- Resolve integrated image distance into a sum of spectral block distances. -/
lemma distance_sum :
    Q.avg (fun u => sqF (image a Q u*T-T*image b Q u)) =
    ∑ i, ∑ j, gap (eig a i) (eig b j)*sqF (tile a b T i j) := by
  have g (u : ℝ) (i j : ι) : tile a b (image a Q u*T-T*image b Q u) i j =
      (level Q (eig a i) u-level Q (eig b j) u) • tile a b T i j := by
    rw [image_eq,image_eq]
    exact fc_tile a b T (fun x => level Q x u) (fun x => level Q x u) i j
  simp_rw [← Block.resolve a b (image a Q _*T-T*image b Q _),g,Block.sq_scale,Grid.sum,
    Grid.mul',dist a b Q k]

/-- The embedding increases squared intertwining error by at most a factor of two. -/
theorem lipschitz :
    Q.avg (fun u => sqF (image a Q u*T-T*image b Q u)) ≤ 2*sqF (X*T-T*Y) := by
  rw [distance_sum a b Q k,← Block.resolve a b (X*T-T*Y)]
  simp only [Finset.mul_sum,tile_comm,Block.sq_scale,← mul_assoc]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (gap_cap _ _) (sqF_nn _)

end

/-! costblock.tex eq:blockaux. The integrated compression of the image
is bounded by the corresponding compression before embedding. -/
section

/-- Bound the mixed trace of embedded images by the original sandwich trace. -/
theorem sandwich_bound (k : Link a b Q) (T : Op ι) :
    Q.avg (fun u => tr (Tᴴ*image a Q u*T*image b Q u)) ≤ tr (Tᴴ*X*T*Y) := by
  have m (u : ℝ) : tr (Tᴴ*image a Q u*T*image b Q u) =
      ∑ i, ∑ j, level Q (eig a i) u*level Q (eig b j) u*sqF (tile a b T i j) := by
    rw [image_eq,image_eq,Block.weighted]
  have v := Block.weighted a b T (eig a) (eig b)
  rw [act_eig,act_eig] at v
  simp_rw [m,Grid.sum,Grid.mul',kernel_moment Q (k.lr _ _)]
  rw [← v]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (kernel_le (eig_nonneg a i) (eig_nonneg b j)) (sqF_nn _)

omit [DecidableEq ι] in
/-- Rewrite the norm of a projection compression as a trace. -/
lemma norm_compress {T : Op ι} (p : Orth T) (r : Xᴴ = X) :
    sqF (T*X*T) = tr (Tᴴ*X*T*X) := by
  rw [square_right p,conjTranspose_mul,r,p.star,← Matrix.mul_assoc,
    rotate _ T]
  simp only [← Matrix.mul_assoc,p.sq]

/-- Compression of the embedded image does not increase the mean squared norm. -/
lemma compress_bound (k : Exact Q (eig a)) {T : Op ι} (p : Orth T) :
    Q.avg (fun u => sqF (T*image a Q u*T)) ≤ sqF (T*X*T) := by
  simp_rw [norm_compress p (image_star a Q _),norm_compress p a.posSemidef.isHermitian.eq]
  exact sandwich_bound a a Q ⟨k,k,k⟩ T

/-- The embedding preserves the mean square after fixed right multiplication. -/
lemma norm_moment (k : Exact Q (eig a)) (T : Op ι) :
    Q.avg (fun u => sqF (image a Q u*T)) = sqF (X*T) := by
  simp_rw [hs_right T (image_star a Q _),hs_right T a.posSemidef.isHermitian.eq]
  exact trace_moment a Q k _

/-- Commutation with the input implies commutation with the image. -/
lemma image_comm {T : Op ι} (p : T*X = X*T) (u : ℝ) :
    T*image a Q u = image a Q u*T := by
  rw [image_eq]
  exact fc_reduce a p (fun x => level Q x u)

end

/-! costblock.tex eq:blockloss. A single finite rule for all the
pinched matrices and their pieces at the fixed starting matrix. -/
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

section
variable (P R : Projectors F ι)

/-- Embed the entire pinching. -/
def sample (u : ℝ) := image (pinch_pos P h) Q u
/-- Embed the block at one letter. -/
def slice (i : F) (u : ℝ) := image (Flow.part_pos H P h i) Q u

/-- Exact moments for the complete pinching and all individual blocks. -/
structure Rule : Prop where
  total : Exact Q (eig (pinch_pos P h))
  piece : ∀ i, Exact Q (eig (Flow.part_pos H P h i))

/-- One rule for all prompts, blocks and paired spectra. -/
structure Book (S : Scan F ι) : Prop where
  rule : ∀ x l, Rule Q h (S.P x l)
  pair : ∀ x l y r, Link (pinch_pos (S.P x l) h) (pinch_pos (S.P y r) h) Q

/-- List the full spectrum and one spectrum per outcome. -/
def spectrumList (i : Option F × ι) : ℝ :=
  match i.1 with
  | none => eig (pinch_pos P h) i.2
  | some j => eig (Flow.part_pos H P h j) i.2

/-- Construct a finite common rule for the entire family of tests. -/
theorem exists_book (S : Scan F ι) : ∃ W : Scheme, Book W h S := by
  let s (i : Point F × Line F × Option F × ι) := spectrumList h (S.P i.1 i.2.1) i.2.2
  obtain ⟨W,k⟩ := exact_scheme s
  have l (x : Point F) (w : Line F) : Rule W h (S.P x w) :=
    ⟨fun i j => k (x,w,none,i) (x,w,none,j),
      fun p i j => k (x,w,some p,i) (x,w,some p,j)⟩
  exact ⟨W,l,fun x w y r =>
    ⟨(l x w).total,(l y r).total,fun i j => k (x,w,none,i) (y,r,none,j)⟩⟩

/-- The image of a pinching commutes with each projector. -/
lemma sample_comm (i : F) (u : ℝ) : P.E i*sample Q h P u = sample Q h P u*P.E i :=
  image_comm _ Q ((pinch_left P H i).trans (pinch_right P H i).symm) u

/-- The full image is positive. -/
lemma sample_pos (u : ℝ) : 0 ≤ sample Q h P u := image_nn _ Q u

/-- Each individual block image is positive. -/
lemma slice_pos (i : F) (u : ℝ) : 0 ≤ slice Q h P i u := image_nn _ Q u

/-! costblock.tex. Functional calculus under block compression
when the scalar function vanishes at zero (sec:flow). -/

/-- Spectral functions preserve an intertwining relation. -/
lemma intertwine (T : Op ι) (g : T*Y = X*T) (f : ℝ → ℝ) :
    T * fc b f = fc a f * T := by
  have m (i : ι) : (basis a).E i * (T*fc b f) = (basis a).E i * (fc a f*T) := by
    have r : (basis a).E i * T * Y = eig a i • ((basis a).E i*T) := by
      rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,mul_eig,Matrix.smul_mul]
    rw [← Matrix.mul_assoc,fc_point b f r,← Matrix.mul_assoc]
    change _ = (basis a).E i * act a (f ∘ eig a) * T
    rw [mul_act,Matrix.smul_mul]
    rfl
  simpa only [← Matrix.sum_mul,(basis a).sum,Matrix.one_mul] using
    (sum_congr (s₁ := univ) rfl (fun i _ => m i))

/-- Identify a block image with the corresponding part of the full image. -/
lemma slice_eq (i : F) (u : ℝ) : slice Q h P i u = sample Q h P u * P.E i := by
  let f (x : ℝ) := level Q x u
  let p := Flow.part_pos H P h i
  have g : P.E i * Flow.part P H i = Flow.part P H i := by
    rw [Flow.part,← Matrix.mul_assoc,← Matrix.mul_assoc,P.proj]
  have m : P.E i * Flow.part P H i = pinch P H * P.E i :=
    g.trans (pinch_right _ _ _).symm
  have r : (1-P.E i)*fc p f = 0 := by
    rw [fc_point p f (a := 0) (by rw [Matrix.sub_mul,Matrix.one_mul,g,sub_self,zero_smul])]
    rw [show f 0 = 0 from zero_mul _,zero_smul]
  rw [slice,sample,image_eq,image_eq]
  change fc p f = fc (pinch_pos P h) f * P.E i
  rw [← intertwine (pinch_pos P h) p _ m]
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at r
  exact r

/-- The individual block images sum to the complete image. -/
lemma sum_slice (u : ℝ) : ∑ i, slice Q h P i u = sample Q h P u := by
  simp only [slice_eq,← Matrix.mul_sum,P.sum,Matrix.mul_one]

/-- An outcome projector fixes its own block image. -/
lemma slice_support (i : F) (u : ℝ) :
    P.E i*slice Q h P i u = slice Q h P i u := by
  rw [slice_eq,← Matrix.mul_assoc,sample_comm,Matrix.mul_assoc,P.proj]

/-! The correlation lost on separate blocks
is exactly the contribution from off-diagonal entries of the mean effect. -/

/-- The pinching commutes with each outcome projector. -/
lemma plain_comm (Z : Op ι) (i : F) : P.E i * pinch P Z = pinch P Z * P.E i :=
  (pinch_left P Z i).trans (pinch_right P Z i).symm

/-- Pull a commuting left factor out of pinching. -/
lemma pull_first {J : Op ι} (c : ∀ i, P.E i*J = J*P.E i) (M : Op ι) :
    pinch P (J*M) = J*pinch P M := by
  simp only [pinch,Matrix.mul_sum,← Matrix.mul_assoc,c]

/-- Pull a commuting right factor out of pinching. -/
lemma pull_last {J : Op ι} (c : ∀ i, P.E i*J = J*P.E i) (M : Op ι) :
    pinch P (M*J) = pinch P M*J := by
  simp only [pinch,Matrix.sum_mul,Matrix.mul_assoc,← c]

/-- The off-diagonal part has zero pinching. -/
lemma zero_off (M : Op ι) : pinch P (off P M) = 0 := by
  rw [off,pinch_sub,diag_id,sub_self]

/-- Pinching the squared off-diagonal part gives the defect. -/
lemma off_square (M : Op ι) : pinch P ((off P M)^2) = defectOp P M := by
  rw [pow_two]
  conv_lhs => arg 2; lhs; rw [off]
  rw [Matrix.sub_mul,pinch_sub,pull_first P (plain_comm P M),zero_off,
    Matrix.mul_zero,sub_zero,off,Matrix.mul_sub,pinch_sub,pull_last P (plain_comm P M),
    defectOp,pow_two,pow_two]

/-- Bound the loss of correlation on separate blocks by the off-diagonal energy. -/
lemma off_leak (M : Op ι) (u : ℝ) :
    tr (sample Q h P u*M*sample Q h P u*M) -
    (∑ i, tr (slice Q h P i u*M*slice Q h P i u*M)) ≤
    sqF (sample Q h P u*off P M) := by
  let J := sample Q h P u
  have c (i : F) : P.E i*J = J*P.E i := sample_comm Q h P i u
  have e : (∑ i, tr (slice Q h P i u*M*slice Q h P i u*M)) =
      tr (J*pinch P M*J*M) := by
    simp only [pinch,Matrix.mul_sum,Matrix.sum_mul,tr_sum]
    apply sum_congr rfl
    intro i _
    rw [slice_eq,← c i]
    simp only [← Matrix.mul_assoc,c]
    rw [Matrix.mul_assoc _ J (P.E i),← c i,← Matrix.mul_assoc]
  have z : tr (J*off P M*J*pinch P M) = 0 := by
    rw [← pinch_pair,pull_last P c,pull_first P c,zero_off]
    simp [tr]
  rw [e,← tr_sub,← Matrix.sub_mul,← Matrix.sub_mul,← Matrix.mul_sub,← off]
  refine le_trans (le_of_eq ?_) (tr_sq_le _)
  change tr (J*off P M*J*M) = tr (J*off P M*(J*off P M))
  rw [← Matrix.mul_assoc]
  conv_rhs => arg 1; rhs; rw [off]
  rw [Matrix.mul_sub,tr_sub,z,sub_zero]

/-! costblock.tex eq:blockloss with the mean POVM in costmean.tex.
The loss is bounded by the defect of the mean effect itself. -/
section

include h in
/-- Pay for an off-diagonal product using the pinching defect. -/
lemma off_pay {M : Op ι} (g : Mᴴ = M) :
    sqF (pinch P H * off P M) ≤ tr (defectOp P M * H^2) := by
  have e := defect_pos P H h.posSemidef.isHermitian.eq
  rw [defectOp,sub_nonneg] at e
  rw [hs_right _ (pinch_pos P h).posSemidef.isHermitian.eq,off_star P g,← pow_two]
  have w : pinch P ((pinch P H)^2) = (pinch P H)^2 := by
    rw [pow_two,pull_first P (plain_comm P H),diag_id]
  have k := pinch_pair P ((off P M)^2) ((pinch P H)^2)
  rw [off_square,w] at k
  rw [← k]
  refine (bound_right e (defect_pos P M g)).trans_eq ?_
  rw [← pinch_pair,defect_pinched]

/-- Control the averaged loss of embedded correlation by the original defect. -/
lemma leak_mean (k : Rule Q h P) {M : Op ι} (g : Mᴴ = M) :
    Q.avg (fun u => tr (sample Q h P u*M*sample Q h P u*M)) -
      (∑ i, Q.avg fun u => tr (slice Q h P i u*M*slice Q h P i u*M)) ≤
    tr (defectOp P M * H^2) := by
  have e := Grid.mono Q.toGrid (off_leak Q h P M)
  rw [Grid.sub,Grid.sum] at e
  exact e.trans ((norm_moment _ Q k.total _).le.trans (off_pay h P g))

end

/-! costblock.tex eq:blockloss for a fixed first prompt. -/
section
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

/-- Squared norm minus the correlation preserved by the mean channel. -/
def loss (Z : Op ι) := sqF Z - tr (Z*L S Z)
/-- Integrated loss of the embedded pinching. -/
def charge := Q.avg (fun u => loss S (sample Q h P u))
/-- Mean trace of the pinching defects weighted by the squared input. -/
def spill (H : Op ι) := (Pts).E (fun x => ∑ i, tr (defectOp P ((S.M x).E i)*H^2))

/-- Separate the pinched mass from the integrated preserved correlation. -/
lemma charge_eq (k : Rule Q h P) :
    charge Q h P S = tr (pinch P H * pinch P H) -
      Q.avg (fun u => tr (sample Q h P u*L S (sample Q h P u))) := by
  have e := norm_moment _ Q k.total 1
  simp only [Matrix.mul_one] at e
  unfold charge loss
  rw [Grid.sub]
  congr 1
  unfold sample
  exact e.trans (by rw [sqF,dot,(pinch_pos P h).posSemidef.isHermitian.eq])

/-- The defect price covers the integrated loss from using separate outcomes. -/
lemma sum_loss (k : Rule Q h P) :
    Q.avg (fun u => tr (sample Q h P u*L S (sample Q h P u))) -
      ∑ i, Q.avg (fun u => tr (slice Q h P i u*L S (slice Q h P i u))) ≤ spill P S H := by
  simp only [L_pair,Grid.draw,Grid.sum,← Draw.sum,← Draw.sub,spill]
  apply Draw.mono
  intro x
  rw [sum_comm,← sum_sub_distrib]
  exact sum_le_sum fun i _ => leak_mean Q h P k (mean_star S x i)

/-- Pay for the separate tests by the common loss and defect price. -/
lemma piece_price (k : Rule Q h P) :
    2*(∑ i, least S (Flow.part P H i)) ≤ charge Q h P S + spill P S H := by
  have e := sum_le_sum (s := univ) fun i _ =>
    common_upper (Flow.part_pos H P h i) Q S (k.piece i)
  rw [← Finset.mul_sum,sum_sub_distrib,← tr_sum,part_sum] at e
  have l := sum_loss Q h P S k
  rw [charge_eq Q h P S k]
  unfold slice at l
  linarith only [e,l]

/-- Pay for the whole test using the common loss alone. -/
lemma whole_price (k : Rule Q h P) :
    2*least S (pinch P H) ≤ charge Q h P S := by
  rw [charge_eq Q h P S k]
  exact common_upper _ Q S k.total

/-! costblock.tex eq:blockloss averaged over the hidden point and direction. -/

/-- Average the integrated loss over the sampled prompts. -/
def average := Flow.readings S (fun P => charge Q h P S)

/-- The averaged defect price equals the trace of the leakage operator. -/
lemma spill_eq (H : Op ι) :
    Flow.readings S (fun P => spill P S H) = tr (leaked S * H^2) := by
  simp only [Flow.readings,spill,leaked,← m_right,mixed_trace,Finset.sum_mul,tr_sum]
  exact (Pts).cong fun x => Draw.flip _ _ _

/-- Bound the whole and separate mean efforts by the same integrated loss. -/
theorem mean_prices (k : Book Q h S) :
    2*whole S H ≤ average Q h S ∧
      2*pieces S H ≤ average Q h S + tr (leaked S * H^2) := by
  have e := (Pts).mono fun x =>
    (S.lines x).mono fun l => whole_price Q h (S.P x l) S (k.rule x l)
  have f := (Pts).mono fun x =>
    (S.lines x).mono fun l => piece_price Q h (S.P x l) S (k.rule x l)
  simp only [Draw.scale,Draw.add] at e f
  rw [← spill_eq]
  exact ⟨e,f⟩

end

/-! Orthogonal mismatch projection for two independent directions (sec:flow). -/
open Real

variable (U V : Op ι)

/-- Root mismatch changes by at most the Frobenius distance. -/
lemma wrong_move :
    √(HS.wrong P R V) ≤ √(HS.wrong P R U) + √(sqF (U-V)) := by
  rw [← aligned_loss,← aligned_loss]
  have e := pay_diff (V-HS.aligned P R V) (U-HS.aligned P R U)
  have w : HS.aligned P R (U-V) = HS.aligned P R U-HS.aligned P R V := by
    simp only [HS.aligned,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib]
  rw [show U-HS.aligned P R U-(V-HS.aligned P R V) =
    U-V-HS.aligned P R (U-V) by rw [w]; abel,aligned_loss P R (U-V)] at e
  refine (sqrt_le_iff.mpr ⟨by positivity,e⟩).trans ?_
  exact add_le_add le_rfl (sqrt_le_sqrt (sub_le_self _ (sum_nonneg fun i _ => sqF_nn _)))

/-- The mismatch of a mean is at most the mean mismatch. -/
lemma wrong_mix (p : Draw A) (T : A → Op ι) :
    HS.wrong P R (mix p.w T) ≤ p.E (fun j => HS.wrong P R (T j)) := by
  simp only [← aligned_loss]
  have w : HS.aligned P R (mix p.w T) = mix p.w (fun i => HS.aligned P R (T i)) := by
    simp only [HS.aligned,← m_left,← m_right,m_sum]
  rw [w,← m_sub]
  exact sub_nonneg.mp (mpos p (fun i => T i-HS.aligned P R (T i)))

/-- Write mismatch as the total squared norm less agreement. -/
lemma wrong_trace (s : Uᴴ = U) :
    HS.wrong P R U = sqF U - ∑ i, tr (U*P.E i*U*R.E i) := by
  simp only [HS.wrong,← read_product P R U]
  simp only [dot,conjTranspose_mul,s,BridgePath.proj_star,
    Matrix.mul_assoc]

end

/-! Conditional mismatch is a squared seminorm (sec:flow). -/
open Real

variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)

/-- Mismatch against two conditionally independent measurements. -/
def localCost (U : Op ι) := p.E fun i => p.E fun j => HS.wrong (T i) (T j) U

/-- The local mismatch cost is nonnegative. -/
lemma local_nn (U : Op ι) : 0 ≤ localCost p T U :=
  p.nn fun _ => p.nn fun _ => wrong_nn _ _ _

/-- Root local mismatch changes by at most the input distance. -/
lemma local_move (U V : Op ι) :
    √(localCost p T V) ≤ √(localCost p T U) + √(sqF (U-V)) := by
  have r (i : A) := p.lift_add (fun j => wrong_move (T i) (T j) U V)
    (fun j => wrong_nn _ _ _) (fun _ => sqF_nn _)
  simp only [Draw.const] at r
  simpa only [Draw.const] using p.lift_add r (fun i => p.nn fun _ => wrong_nn _ _ _)
    (fun _ => sqF_nn _)

/-- The local mismatch cost is convex under averaging. -/
lemma local_mix (q : Draw B) (Z : B → Op ι) :
    localCost p T (mix q.w Z) ≤ q.E (fun i => localCost p T (Z i)) := by
  unfold localCost
  rw [Draw.flip q p]
  refine p.mono fun i => ?_
  rw [Draw.flip q p]
  exact p.mono fun j => wrong_mix (T i) (T j) q Z

/-- Compute local mismatch using the averaged point effects. -/
lemma local_trace {U : Op ι} (s : Uᴴ = U) :
    localCost p T U = sqF U - ∑ i, tr (U*(M₀).E i*U*(M₀).E i) := by
  simp only [localCost,wrong_trace _ _ _ s,Draw.sub,Draw.const,Draw.sum,Leakage.avg,
    ← m_left,← m_right,mixed_trace]
  apply congrArg (fun z => sqF U - z)
  refine sum_congr rfl fun i _ => ?_
  exact p.flip p (fun l r => tr (U*(T l).E i*U*(T r).E i))

end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
