import Connes.GapFormal.BlockWeights

/-! costramp.tex, eq:rampdist. Spectral comparison for any rectangular block between two cutoffs. -/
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

namespace Block
open BridgeLift Ramp

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill

variable {Q : Grid}

section
variable (T : Op ι) (i j : ι)

section

omit [DecidableEq ι] in
/-- Real scaling multiplies the squared Frobenius norm by the squared factor. -/
lemma sq_scale (c : ℝ) : sqF (c • T) = c^2 * sqF T := by
  rw [sqF,dot,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    tr_smul,tr_smul,sqF,dot]
  ring

/-- Evaluate the cutoff difference in each spectral block. -/
lemma tile_diff (u : ℝ) : tile a b (J a u*T-T*J b u) i j =
    (cut (eig a i) u - cut (eig b j) u) • tile a b T i j := by
  rw [tile_sub]
  unfold tile Ramp.J
  rw [← Matrix.mul_assoc,mul_act,Matrix.smul_mul,Matrix.smul_mul,← Matrix.mul_assoc _ T,
    Matrix.mul_assoc _ (act b _) ((basis b).E j),act_mul,Matrix.mul_smul,sub_smul]

/-- Sum the integrated scalar distances against squared block norms. -/
lemma integrated (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u*T-T*J b u)) =
    ∑ i, ∑ j, distance (eig a i) (eig b j) * sqF (tile a b T i j) := by
  simp_rw [← resolve a b (J a _*T-T*J b _),tile_diff,sq_scale,
    Grid.norm_sum,Grid.norm_mul',scalar a b k]

/-- Use the scalar Lipschitz estimate in one block. -/
lemma tile_lip : distance (eig a i) (eig b j) * sqF (tile a b T i j) ≤
    sqF (tile a b (X*T-T*Y) i j) := by
  rw [tile_comm,sq_scale]
  exact mul_le_mul_of_nonneg_right (lip (eig_nonneg a i) (eig_nonneg b j)) (sqF_nn _)

/-- Bound the integrated intertwining error by its original squared norm. -/
theorem contraction (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u*T-T*J b u)) ≤ sqF (X*T-T*Y) := by
  rw [integrated a b T k,← resolve a b (X*T-T*Y)]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => tile_lip a b T i j

/-- Specialize to the identity block for a matrix difference estimate. -/
theorem lipschitz (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u - J b u)) ≤ sqF (X-Y) := by
  simpa only [Matrix.mul_one,Matrix.one_mul] using contraction a b 1 k

end

/-! costramp.tex eq:rampdist, the contribution from different labels. -/

/-- Evaluate the squared block norm after multiplying on the left. -/
lemma tile_l : sqF (tile a b (X*T) i j) = (eig a i)^2*sqF (tile a b T i j) := by
  unfold tile
  rw [← Matrix.mul_assoc,mul_eig,Matrix.smul_mul,Matrix.smul_mul,sq_scale]

/-- Evaluate the squared block norm after multiplying on the right. -/
lemma tile_r : sqF (tile a b (T*Y) i j) = (eig b j)^2*sqF (tile a b T i j) := by
  unfold tile
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Y,eig_mul,Matrix.mul_smul,sq_scale]

/-- Bound the integrated error of different labels by the two separate costs. -/
theorem different (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u*T-T*J b u)) ≤ (sqF (X*T) + sqF (T*Y))/t := by
  rw [integrated a b T k,← resolve a b (X*T),← resolve a b (T*Y)]
  simp only [← sum_add_distrib,Finset.sum_div,tile_l,tile_r]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← add_mul,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (separate (eig_nonneg a i) (eig_nonneg b j)) (sqF_nn _)

end

/-! costramp.tex, weighted Cauchy before eq:rampdist. Keeping zero
denominators at zero works also on the nullspaces. -/
section
variable {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (L R U : Op ι)

omit [DecidableEq ι] in
/-- Pull real factors out of both arguments of the matrix inner product. -/
lemma dot_scale (x y : ℝ) : dot (x • R) (y • L) = x*y*dot R L := by
  rw [dot,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,tr_smul,
    tr_smul,dot]
  ring

omit [DecidableEq ι] in
/-- Bound the weighted squared difference before dividing by either eigenvalue. -/
lemma square_weights (x y : ℝ) :
    x^2*y^2*sqF (R-L) ≤ (x^2+y^2)*(y^2*sqF L+x^2*sqF R) := by
  have r := sqF_nn (x^2 • R + y^2 • L)
  rw [plus,sq_scale,sq_scale,dot_scale] at r
  rw [diff]
  linarith only [r]

include p q
omit [DecidableEq ι] in
/-- Weighted Cauchy inequality including the zero eigenvalue cases. -/
lemma cauchy_weights : x*y*sqF (R-L) ≤
    (x^2+y^2)*(x⁻¹*y*sqF L+x*y⁻¹*sqF R) := by
  rcases p.eq_or_lt with a|a
  · simp [← a]
  rcases q.eq_or_lt with d|d
  · simp [← d]
  have e := square_weights L R x y
  field_simp
  linarith only [e]

omit [DecidableEq ι] in
/-- Use the balanced scalar bound for matching spectral blocks. -/
lemma balanced_weights (k : R-L = (x-y) • U) :
    distance x y * sqF U ≤ sqF (R-L)/2 + (x⁻¹*y*sqF L+x*y⁻¹*sqF R) := by
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with a|a
  · have r : x = 0 := by nlinarith only [a,sq_nonneg y]
    have s : y = 0 := by nlinarith only [a,sq_nonneg x]
    have d := mul_le_mul_of_nonneg_right (lip p q) (sqF_nn U)
    rw [k,sq_scale]
    simpa [r,s] using d
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ) < 2 by norm_num) a)
  have w := cauchy_weights p q L R
  rw [k,sq_scale] at w ⊢
  have h := mul_le_mul_of_nonneg_right (balanced p q) (sqF_nn U)
  linarith only [h,w]

end

/-! costramp.tex eq:rampdist, matching blocks. -/
section

/-- Moore-Penrose inverse of a positive matrix by spectral evaluation. -/
def pinv := act a fun i => (eig a i)⁻¹

/-- Trace weight using the generalized inverse of the first operator. -/
def fee (Z : Op ι) (T : Op ι) := tr (Tᴴ * pinv a * T * Z)

variable (T L R : Op ι)

/-- Rewrite the reversed trace weight by cyclicity. -/
lemma fee_rev : fee b X Rᴴ = tr (Rᴴ * X * R * pinv b) := by
  rw [fee,conjTranspose_conjTranspose,Matrix.mul_assoc (R * pinv b),
    rotate (R * pinv b),← Matrix.mul_assoc]

/-- Integrate the matching estimate with both inverse weights. -/
lemma joint_bound (k : Paired a b Q) (e : X*T-T*Y = R-L) :
    Q.normInt (fun u => sqF (J a u*T-T*J b u)) ≤
      sqF (X*T-T*Y)/2 + (fee a Y L + fee b X Rᴴ) := by
  rw [integrated a b T k,← resolve a b (X*T-T*Y),fee_rev]
  have f := weighted a b L (fun i => (eig a i)⁻¹) (eig b)
  have g := weighted a b R (eig a) (fun i => (eig b i)⁻¹)
  rw [act_eig] at f g
  unfold fee pinv
  rw [← f,← g]
  simp only [Finset.sum_div,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have d := tile_comm a b T i j
  rw [e,tile_sub] at d
  rw [e,tile_sub]
  exact balanced_weights (eig_nonneg a i) (eig_nonneg b j) _ _ _ d

/-- Fraction assigned to the squared intertwining error. -/
def blend : ℝ := 74/143

/-- Interpolate the matching estimate with the unweighted contraction. -/
theorem matching (k : Paired a b Q) (e : X*T-T*Y = R-L) :
    Q.normInt (fun u => sqF (J a u*T-T*J b u)) ≤
      blend*sqF (X*T-T*Y) + 2*(1-blend)*(fee a Y L + fee b X Rᴴ) := by
  unfold blend
  linarith only [joint_bound a b T L R k e,contraction a b T k]

end

/-! Functional calculus with degeneracy and singular pinched blocks. -/

/-- An operator commuting with the input commutes with its spectral functions. -/
lemma fc_reduce {D : Op ι} (k : D*X = X*D) (f : ℝ → ℝ) :
    D * fc a f = fc a f * D := by
  apply BridgeWalsh.proj_ext (basis a)
  intro i
  have g : (fc a f * D) * (basis a).E i =
      f (eig a i) • (D * (basis a).E i) := by
    have r := fc_point a f (Y := (D * (basis a).E i)ᴴ) (a := eig a i) (by
      rw [conjTranspose_mul,(orth (basis a) i).star,Matrix.mul_assoc]
      have c := congrArg Matrix.conjTranspose k
      simp only [conjTranspose_mul,a.posSemidef.isHermitian.eq] at c
      rw [← c,← Matrix.mul_assoc,mul_eig,Matrix.smul_mul])
    have t := congrArg Matrix.conjTranspose r
    rw [conjTranspose_mul,fc_herm,conjTranspose_conjTranspose,conjTranspose_smul,
      star_trivial,conjTranspose_conjTranspose,← Matrix.mul_assoc] at t
    exact t
  rw [g,Matrix.mul_assoc]
  change D * (act a (f ∘ eig a) * (basis a).E i) = _
  rw [act_mul,Matrix.mul_smul]
  rfl

/-- The spectral generalized inverse is Hermitian. -/
lemma pinv_herm : (pinv a)ᴴ = pinv a := act_hermitian a _

/-- The spectral inverse satisfies its generalized inverse identity. -/
lemma pinv_gen : pinv a * X * pinv a = pinv a := by
  have l : (fun i => (eig a i)⁻¹) * eig a * (fun i => (eig a i)⁻¹) =
      (fun i => (eig a i)⁻¹) := by
    ext i
    simp only [Pi.mul_apply]
    by_cases d : eig a i = 0
    · simp [d]
    rw [inv_mul_cancel₀ d,one_mul]
  have e := congrArg (act a) l
  rw [map_mul,map_mul,act_eig] at e
  exact e

/-! costramp.tex eq:bessel. The four rectangular blocks of H(E−D). -/
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

section

/-- Matched row of the first discarded column block. -/
def front (H E D : Op ι) := E * H * E * (1-D)
/-- Complementary row of the first discarded column block. -/
def rear (H E D : Op ι) := (1-E) * H * E * (1-D)
/-- Matched row of the opposite column block. -/
def leak (H E D : Op ι) := E * H * ((1-E)*D)
/-- Complementary row of the opposite column block. -/
def rest (H E D : Op ι) := (1-E) * H * ((1-E)*D)
/-- Difference of the two compressed actions on a common block. -/
def matchOp (H E D : Op ι) := E*H*E*D - E*D*H*D

/-- Squared cost of changing the projector. -/
def delta (H E D : Op ι) := sqF (H*(E-D))

/-- Split the squared norm by two complementary row projectors. -/
lemma split_l (e : Orth E) (Z : Op ι) :
    sqF (E*Z) + sqF ((1-E)*Z) = sqF Z := by
  rw [square_left e,square_left (orth_complement e),← tr_add,← Matrix.add_mul,
    ← Matrix.mul_add,show E+(1-E)=1 by abel,Matrix.mul_one]
  rfl

/-- Split the squared norm by two complementary column projectors. -/
lemma split_r (e : Orth E) (Z : Op ι) :
    sqF (Z*E) + sqF (Z*(1-E)) = sqF Z := by
  have g := split_l e Zᴴ
  rw [← adj (Z*E),← adj (Z*(1-E)),conjTranspose_mul,conjTranspose_mul,
    e.star,(orth_complement e).star,← adj Z]
  exact g

omit [DecidableEq ι] in
/-- Negation preserves the squared Frobenius norm. -/
lemma neg_sq (Z : Op ι) : sqF (-Z) = sqF Z := by simp [sqF,dot]

omit [DecidableEq ι] in
/-- Exchanging the projectors preserves the change cost. -/
lemma delta_sym (H E D : Op ι) : delta H E D = delta H D E := by
  unfold delta
  rw [← neg_sq,← Matrix.mul_neg,neg_sub]

include e d in
/-- Resolve the change cost into four squared block norms. -/
theorem split_delta (H : Op ι) : delta H E D =
    sqF (front H E D) + sqF (rear H E D) + sqF (leak H E D) + sqF (rest H E D) := by
  have g := split_r d (H*(E-D))
  have l : H*(E-D)*D = -(H*((1-E)*D)) := by
    rw [Matrix.mul_assoc,Matrix.sub_mul,d.sq,Matrix.sub_mul,Matrix.one_mul,
      ← Matrix.mul_neg,neg_sub]
  have r : H*(E-D)*(1-D) = H*E*(1-D) := by
    rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub D,Matrix.mul_one,d.sq,
      sub_self,sub_zero,Matrix.mul_assoc]
  rw [l,r,neg_sq] at g
  rw [delta,← g,← split_l e (H*((1-E)*D)),← split_l e (H*E*(1-D))]
  unfold front rear leak rest
  simp only [Matrix.mul_assoc]
  abel

end

/-! The cross term is a product of the two
unused blocks, by cyclicity. -/
section
variable (r : Hᴴ = H)

include e d r

/-- Compute the adjoint of the opposite leakage block. -/
lemma leak_star : (leak H D E)ᴴ = E*(1-D)*H*D := by
  simp only [leak,conjTranspose_mul,d.star,e.star,(orth_complement d).star,r,Matrix.mul_assoc]

/-- Express the matching difference by the two leakage blocks. -/
lemma match_difference : matchOp H E D = (leak H D E)ᴴ - leak H E D := by
  rw [leak_star e d r]
  simp only [matchOp,leak,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_assoc]
  abel

/-- Exchanging the projectors negates the adjoint of the matching difference. -/
lemma transpose_match : (matchOp H E D)ᴴ = -matchOp H D E := by
  rw [match_difference e d r,match_difference d e r,conjTranspose_sub,
    conjTranspose_conjTranspose,neg_sub]

omit e d r [DecidableEq ι] in
/-- Remove one copy of a projector under the trace. -/
lemma compress_tr (P T : Op ι) (h : Orth P) : tr (P*T*P) = tr (T*P) := by
  rw [Matrix.mul_assoc,rotate P,Matrix.mul_assoc,h.sq]

/-- Transfer the leakage cross term to the complementary row blocks. -/
lemma cross :
    dot ((leak H D E)ᴴ) (leak H E D) = dot ((rear H E D)ᴴ) (rear H D E) := by
  rw [dot_sym,dot,dot,conjTranspose_conjTranspose,leak_star e d r,leak_star d e r]
  unfold rear
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ E E,e.sq,Matrix.mul_assoc _ (1-D) (1-D),(orth_complement d).sq]
  have k := compress_tr D ((1-E)*H*E*(1-D)*H) d
  have g := compress_tr (1-E) (H*E*(1-D)*H*D) (orth_complement e)
  simp only [← Matrix.mul_assoc] at k g
  rw [k,g]
  simp only [Matrix.mul_assoc]
  rw [rotate (1-E)]
  simp only [Matrix.mul_assoc]

/-- Bound the matching difference using leakage and complementary blocks. -/
lemma match_bound :
    sqF (matchOp H E D) ≤ sqF (leak H E D) + sqF (leak H D E) +
      sqF (rear H D E) + sqF (rear H E D) := by
  have g := sqF_nn ((rear H E D)ᴴ + rear H D E)
  rw [plus,adj] at g
  rw [match_difference e d r,diff,adj,cross e d r]
  linarith only [g]

end

/-! Schur complement proof of the Bessel
bound, working directly with the pinching's Moore-Penrose inverse. -/
section

include h in
/-- Compress a generalized inverse by a dominated operator. -/
lemma schur {C : Op ι} (r : Cᴴ = C) (s : C*H*C = C) : H*C*H ≤ H := by
  have p := HS.push_le h (1-C*H)
  simp only [Matrix.mul_zero,Matrix.zero_mul,conjTranspose_sub,conjTranspose_one,
    conjTranspose_mul,h.posSemidef.isHermitian.eq,r,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul] at p
  have t : H*C*H*(C*H) = H*C*H := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc H C H,Matrix.mul_assoc H _ C,
      s,Matrix.mul_assoc]
  rw [t,← Matrix.mul_assoc H C H] at p
  exact sub_nonneg.mp (by simpa only [sub_self,sub_zero] using p)

include e in
/-- Restrict the generalized inverse to one pinching block. -/
lemma inner_gen (k : E*X = E*H*E) (l : E*X = X*E) :
    E * pinv a * E * H * (E * pinv a * E) = E * pinv a * E := by
  have m : E * pinv a = pinv a * E := fc_reduce a l (fun x => x⁻¹)
  have w : E * pinv a * E = E * pinv a := by
    rw [Matrix.mul_assoc,← m,← Matrix.mul_assoc,e.sq]
  calc
    _ = E * pinv a * (E*H*E) * pinv a * E := by simp only [Matrix.mul_assoc]
    _ = E * pinv a * E := by
      rw [← k,← Matrix.mul_assoc,w,Matrix.mul_assoc E,Matrix.mul_assoc E,pinv_gen,w]

include h e in
/-- Apply the Schur bound to the block entering the inverse weight. -/
lemma block_schur (k : E*X = E*H*E) (l : E*X = X*E) (T : Op ι) :
    (E*H*T)ᴴ*pinv a*(E*H*T) ≤ Tᴴ*H*T := by
  have p := schur h (C := E*pinv a*E)
    (by rw [conjTranspose_mul,conjTranspose_mul,e.star,pinv_herm,Matrix.mul_assoc])
    (inner_gen a e k l)
  simpa only [conjTranspose_mul,h.posSemidef.isHermitian.eq,e.star,Matrix.mul_assoc]
    using HS.push_le p T

end

/-! Pair the Schur inequality with the other
pinched operator, then use Young's inequality with the final blend. -/
section

include e d in
/-- Identify the trace cost as the pairing of two discarded blocks. -/
lemma fee_dot (k : Y*D = D*H*D) :
    tr (((1-E)*D)ᴴ * H * ((1-E)*D) * Y) =
    dot (front H D E)ᴴ (rest H E D) := by
  rw [dot,conjTranspose_conjTranspose,rotate _ Y,conjTranspose_mul,d.star,
    (orth_complement e).star]
  unfold front rest
  simp only [← Matrix.mul_assoc]
  rw [k,Matrix.mul_assoc _ (1-E) (1-E),(orth_complement e).sq]

omit [DecidableEq ι] in
/-- Use the chosen mixture weights to pay for the block cross term. -/
lemma young (T U : Op ι) :
    2*(1-blend)*dot Tᴴ U ≤ (blend-1/t)*sqF T + blend*sqF U := by
  have p := sqF_nn ((69:ℝ) • Tᴴ - (74:ℝ) • U)
  rw [diff,sq_scale,sq_scale,adj,dot_scale] at p
  unfold blend t
  linarith only [p]

include h e d b in
/-- Bound the inverse trace weight by the discarded block costs. -/
theorem bessel (k : E*X = E*H*E) (l : X*E = E*H*E) (z : Y*D = D*H*D) :
    2*(1-blend)*fee a Y (leak H E D) ≤
      (blend-1/t)*sqF (front H D E) + blend*sqF (rest H E D) := by
  have g := bound_left (block_schur a h e k (k.trans l.symm) ((1-E)*D)) b
  rw [fee_dot e d z] at g
  exact (mul_le_mul_of_nonneg_left g (show 0 ≤ 2*(1-blend) by norm_num [blend])).trans
    (young _ _)

end

/-! costramp.tex eq:rampdist. Both same-label estimates with the
two discarded ends of the rectangular decomposition. -/
section

/-- Sum of the two discarded end costs for one label. -/
def ends (H E D : Op ι) := sqF (front H E D) + sqF (front H D E)

include h e d in
/-- Bound the matching difference and both ends by twice the change cost. -/
lemma match_total : sqF (matchOp H E D) + ends H E D ≤ 2*delta H E D := by
  have r := split_delta d e H
  rw [delta_sym H D] at r
  unfold ends
  linarith only [r,split_delta e d H,match_bound e d h.posSemidef.isHermitian.eq,
    sqF_nn (rest H E D),sqF_nn (rest H D E)]

include h e d in
/-- Charge the integrated matching error and both ends to the blended cost. -/
lemma match_charge (l : E*X = E*H*E) (m : X*E = E*H*E)
    (z : D*Y = D*H*D) (w : Y*D = D*H*D) (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u*(E*D)-(E*D)*J b u)) + ends H E D/t ≤
      2*blend*delta H E D := by
  have r : X*(E*D)-(E*D)*Y = matchOp H E D := by
    rw [← Matrix.mul_assoc,m,Matrix.mul_assoc E D Y,z,matchOp]
    simp only [Matrix.mul_assoc]
  have c := matching a b (E*D) (leak H E D) (leak H D E)ᴴ k
    (r.trans (match_difference e d h.posSemidef.isHermitian.eq))
  rw [r,conjTranspose_conjTranspose] at c
  have f := bessel a b h e d l m w
  have g := bessel b a h d e z w m
  have j := split_delta d e H
  rw [delta_sym H D] at j
  unfold ends
  simp only [blend,t] at f g c ⊢
  linarith only [j,split_delta e d H,match_bound e d h.posSemidef.isHermitian.eq,f,g,c]

include h e d in
/-- Keep a deduction for discarded ends in the contraction estimate. -/
lemma match_lip (m : X*E = E*H*E) (z : D*Y = D*H*D) (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u*(E*D)-(E*D)*J b u)) + ends H E D/t ≤
      2*delta H E D - (1-1/t)*ends H E D := by
  have l := contraction a b (E*D) k
  have r : X*(E*D)-(E*D)*Y = matchOp H E D := by
    rw [← Matrix.mul_assoc,m,Matrix.mul_assoc E D Y,z,matchOp]
    simp only [Matrix.mul_assoc]
  rw [r] at l
  unfold t
  linarith only [l,match_total h e d]

end

/-! costramp.tex. Positive block compressions of the cutoff (sec:ramp). -/
section

include e in
omit [DecidableEq ι] in
/-- One copy of a commuting projector suffices in a compression. -/
lemma compress_eq (p : E*X = X*E) : E*X*E = X*E := by
  rw [p,Matrix.mul_assoc,e.sq]

include e a in
omit [DecidableEq ι] in
/-- The projection of a commuting positive matrix is positive. -/
lemma part_pos (p : E*X = X*E) : 0 ≤ X*E := by
  rw [← compress_eq e p]
  exact self_nn a e.star

include e a in
/-- A commuting positive matrix dominates its projection. -/
lemma part_le (p : E*X = X*E) : X*E ≤ X := by
  rw [← sub_nonneg,← show X*(1-E) = X-X*E by rw [Matrix.mul_sub,Matrix.mul_one]]
  apply part_pos a (orth_complement e)
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,p]

/-- Contribution of a single outcome to the squared distance. -/
def row (X Y E D : Op ι) := sqF (X*E) + sqF (Y*D) - 2*tr (X*E*Y)

include a e d in
omit [DecidableEq ι] in
/-- Express the matching block cross term as a trace. -/
lemma cross_dot (p : E*X = X*E) (q : D*Y = Y*D) :
    dot (X*(E*D)) ((E*D)*Y) = tr (X*E*(Y*D)) := by
  rw [dot,conjTranspose_mul,conjTranspose_mul,e.star,d.star,a.posSemidef.isHermitian.eq]
  have k : D*E*X*(E*D*Y) = D*(E*X*E)*(D*Y) := by simp only [Matrix.mul_assoc]
  rw [k,compress_eq e p,Matrix.mul_assoc,rotate D,Matrix.mul_assoc,
    compress_eq d q]

include a b e d in
/-- Bound the outcome contribution by matching and discarded costs. -/
lemma row_bound (p : E*X = X*E) (q : D*Y = Y*D) :
    row X Y E D ≤ sqF (X*(E*D)-(E*D)*Y) +
      (sqF (X*E*(1-D)) + sqF (Y*D*(1-E))) := by
  have f := bound_right (part_le b d q) (part_pos a e p)
  have c : sqF (E*D*Y) = sqF (Y*D*E) := by
    rw [← adj,conjTranspose_mul,conjTranspose_mul,e.star,d.star,
      b.posSemidef.isHermitian.eq,Matrix.mul_assoc]
  rw [row,diff,c,cross_dot a e d p q,← Matrix.mul_assoc]
  linarith only [f,split_r d (X*E),split_r e (Y*D)]

end

/-! Scalar square moment of a lost end. -/

/-- The cutoff of a pinching commutes with each outcome projector. -/
lemma cut_comm (p : E*X = X*E) (u : ℝ) : E*J a u = J a u*E :=
  fc_reduce a p (fun x => cut x u)

/-- Express a left product norm as a trace against the square. -/
lemma hs_right (T : Op ι) (p : Xᴴ = X) : sqF (X*T) = tr (T*Tᴴ*X^2) := by
  rw [sqF,dot,conjTranspose_mul,p,← Matrix.mul_assoc,rotate _ T,pow_two]
  simp only [Matrix.mul_assoc]

/-- Integrate the squared norm of the cutoff acting on a block. -/
lemma cut_moment (k : Fits Q (eig a)) (T : Op ι) :
    Q.normInt (fun u => sqF (J a u*T)) = sqF (X*T)/t := by
  simp_rw [hs_right T (cut_nn a _).posSemidef.isHermitian.eq]
  rw [Grid.normInt,trace_pair a k,hs_right T a.posSemidef.isHermitian.eq]
  unfold scale t
  ring

/-- Evaluate the normalized square moment of a discarded end. -/
lemma front_moment (p : X*E = E*H*E) (k : Fits Q (eig a)) (D : Op ι) :
    Q.normInt (fun u => sqF (J a u*E*(1-D))) = sqF (front H E D)/t := by
  simp_rw [Matrix.mul_assoc (J a _) E]
  rw [cut_moment a k,← Matrix.mul_assoc,p,front]

include e d in
/-- Bound the integrated row cost by matching cost and both end moments. -/
lemma row_norm (l : E*X = E*H*E) (m : X*E = E*H*E)
    (z : D*Y = D*H*D) (w : Y*D = D*H*D) (k : Paired a b Q) :
    Q.normInt (fun u => row (J a u) (J b u) E D) ≤
    Q.normInt (fun u => sqF (J a u*(E*D)-(E*D)*J b u)) + ends H E D/t := by
  refine (Q.norm_mono fun u => row_bound (cut_nn a u) (cut_nn b u) e d
    (cut_comm a (l.trans m.symm) u) (cut_comm b (z.trans w.symm) u)).trans_eq ?_
  rw [Grid.norm_add,Grid.norm_add,front_moment a m k.lhs,front_moment b w k.rhs,
    ends,add_div]

end Block
end Grove
end MIPStar.GapFormal.ScalePrice
