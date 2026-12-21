import Connes.GapFormal.HarmonicSecond

/-! costweighted.tex eq:deduct. Price the cross term in both signs. -/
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

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

section

/-- Signed cross term of the two leakage blocks. -/
def interaction (H E D : Op ι) := -2*dot (leak H D E)ᴴ (leak H E D)
/-- Trace pairing with the projector difference on both sides. -/
def offset (H E D : Op ι) := tr (H*(E-D)*H*(E-D))
/-- Combined inverse trace weight of the two leakage blocks. -/
def burden (H E D : Op ι) := Block.fee a Y (leak H E D) + Block.fee b X (leak H D E)

include h e d b in
/-- Compare one inverse weight with a discarded block pairing. -/
lemma regional (k : E*X = E*H*E) (l : X*E = E*H*E) (z : Y*D = D*H*D) :
    Block.fee a Y (leak H E D) ≤ dot (Block.front H D E)ᴴ (rest H E D) := by
  have g := bound_left (block_schur a h e k (k.trans l.symm) ((1-E)*D)) b
  rw [fee_dot e d z] at g
  exact g

include h e d b in
/-- Charge a weighted inverse term to the two discarded costs. -/
lemma local_young (k : E*X = E*H*E) (l : X*E = E*H*E) (z : Y*D = D*H*D)
    (r : ℝ) (w : 0 ≤ r) :
    2*r*Block.fee a Y (leak H E D) ≤ r^2*sqF (Block.front H D E) + sqF (rest H E D) := by
  have g := mul_le_mul_of_nonneg_left (regional a b h e d k l z)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) w)
  have t := sqF_nn (r • (Block.front H D E)ᴴ - (1:ℝ) • rest H E D)
  rw [diff,Block.sq_scale,Block.sq_scale,dot_scale,adj] at t
  linarith only [t,g]

include h e d in
/-- Keep both signs of the leakage cross term in the matching comparison. -/
lemma both_cross :
    sqF (matchOp H E D) + 2*(-interaction H E D) ≤ sqF (leak H E D) +
      sqF (leak H D E) + sqF (rear H D E) + sqF (rear H E D) := by
  have g := sqF_nn ((rear H E D)ᴴ - rear H D E)
  rw [diff,adj] at g
  rw [match_difference e d h.posSemidef.isHermitian.eq,diff,adj,interaction,
    Block.cross e d h.posSemidef.isHermitian.eq]
  linarith only [g]

end

/-! Retain either sign of the common correction. -/
variable (l : E*X = E*H*E) (m : X*E = E*H*E)
  (z : D*Y = D*H*D) (w : Y*D = D*H*D)

section

include h e d

/-- The spare mass is nonnegative. -/
lemma spare_nn : 0 ≤ spare H E D := by
  unfold spare
  linarith only [match_total h e d]

include l m z w

/-- Bound the common inverse cost both with and without the signed correction. -/
lemma alternatives {r : ℝ} (v : 0 ≤ r) :
    2*r*burden a b H E D ≤ r^2*ends H E D + spare H E D ∧
    2*r*burden a b H E D ≤ r^2*ends H E D + spare H E D + 2*interaction H E D := by
  have f := local_young a b h e d l m w r v
  have g := local_young b a h d e z w m r v
  have k := split_delta d e H
  rw [delta_sym H D] at k
  unfold burden spare ends
  constructor
  · linarith only [f,g,k,split_delta e d H,match_bound e d h.posSemidef.isHermitian.eq]
  · linarith only [f,g,k,split_delta e d H,both_cross h e d]

end

/-! Two components of the common energy. -/
section

/-- Weight a one-sided missed block by the input square root on both sides. -/
def wing (E D : Op ι) := sandwich h ((1-E)*D)

/-- Evaluate a pairing of two square root sandwiches. -/
lemma sand_any (U V : Op ι) :
    dot (sandwich h U) (sandwich h V) = tr (H*Uᴴ*H*V) := by
  rw [dot,sandwich,sandwich,conjTranspose_mul,conjTranspose_mul,root_star]
  calc
    _ = tr (root h*(Uᴴ*H*V)*root h) := by
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc (root h) (root h),root_sq]
    _ = _ := by rw [cycle,root_sq]; simp only [Matrix.mul_assoc]

include e d

/-- Compute the adjoint of a weighted missed block. -/
lemma wing_star : (wing h E D)ᴴ = sandwich h (D*(1-E)) := by
  simp only [wing,sandwich,conjTranspose_mul,root_star,d.star,
    (orth_complement e).star,Matrix.mul_assoc]

/-- Recover the weighted projector difference from the two missed blocks. -/
lemma wing_sum : wing h D E - (wing h E D)ᴴ = sandwich h (E-D) := by
  rw [wing_star h e d,wing,sandwich,sandwich,sandwich,← Matrix.sub_mul,← Matrix.mul_sub]
  rw [Matrix.sub_mul,Matrix.mul_sub D,Matrix.one_mul,Matrix.mul_one]
  rw [sub_sub_sub_cancel_right]

include l m b z in
/-- Each inverse trace weight is bounded by a squared missed block norm. -/
lemma wing_fee : Block.fee a Y (leak H E D) ≤ sqF (wing h E D) := by
  refine (bound_left (block_schur a h e l (l.trans m.symm) ((1-E)*D)) b).trans_eq ?_
  rw [wing,sqF,sand_any]
  have s : (1-E)*D*Y = (1-E)*D*H*D := by
    rw [Matrix.mul_assoc,z]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ ((1-E)*D) Y,s,conjTranspose_mul,d.star,(orth_complement e).star]
  simp only [Matrix.mul_assoc]
  rw [rotate D]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ D D,d.sq,rotate _ D,← Matrix.mul_assoc D _ H,rotate _ H]
  simp only [Matrix.mul_assoc]

end

/-! The Bessel contributions and their shared cross term. -/
section

include e d

/-- The weighted missed blocks have the same cross term as the leakage blocks. -/
lemma wing_dot : dot (wing h D E) (wing h E D)ᴴ = dot (leak H D E)ᴴ (leak H E D) := by
  rw [dot_sym,wing_star h e d,wing,sand_any,conjTranspose_mul,
    (orth_complement e).star,d.star,dot,conjTranspose_conjTranspose]
  unfold Block.leak
  rw [Matrix.mul_assoc (H*_) H _,rotate (H*((1-E)*D))]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ E E,e.sq]
  have k := compress_tr D (H*(1-D)*E*H*(1-E)) d
  simp only [← Matrix.mul_assoc] at k
  rw [k]

include h l m z w in
/-- The trace offset covers the inverse costs and their signed interaction. -/
theorem offset_lb : burden a b H E D + interaction H E D ≤ offset H E D := by
  have u := wing_fee a b h e d l m z
  have v := wing_fee b a h d e z w l
  rw [offset,← sand_sq h (by rw [conjTranspose_sub,e.star,d.star]),
    ← wing_sum h e d,diff,adj,wing_dot h e d,burden,interaction]
  linarith only [u,v]

include h in
/-- The trace offset is nonnegative. -/
lemma offset_nn : 0 ≤ offset H E D := by
  rw [offset,← sand_sq h (by rw [conjTranspose_sub,e.star,d.star])]
  exact sqF_nn _

end

/-! Vanishing contributions at zero denominators. -/

include h in
/-- A zero positive sandwich forces the corresponding matrix product to vanish. -/
lemma null_pull {T : Op ι} (s : Tᴴ*H*T = 0) : Tᴴ*H = 0 := by
  have c : root h * T = 0 := by
    apply Optimize.frobenius_zero
    rw [sqF,dot,conjTranspose_mul,root_star,Matrix.mul_assoc,← Matrix.mul_assoc (root h),
      root_sq,← Matrix.mul_assoc,s]
    simp [tr]
  have g := congrArg Matrix.conjTranspose c
  rw [conjTranspose_mul,root_star,conjTranspose_zero] at g
  rw [← root_sq h,← Matrix.mul_assoc,g,Matrix.zero_mul]

include h e l in
/-- Zero eigenvalue blocks of the pinching annihilate the projected input. -/
lemma null_basis (i : ι) (v : eig a i = 0) : (basis a).E i * E * H = 0 := by
  have g : (E*(basis a).E i)ᴴ * H * (E*(basis a).E i) = 0 := by
    rw [conjTranspose_mul,(orth _ _).star,e.star]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E H _,← Matrix.mul_assoc (E*H),← l,Matrix.mul_assoc E X ((basis a).E i),
      eig_mul,v,zero_smul,Matrix.mul_zero,Matrix.mul_zero]
  have r := null_pull h g
  rwa [conjTranspose_mul,(orth _ _).star,e.star] at r

include h e l in
/-- The left leakage block vanishes on the singular left axis. -/
lemma null_left (i j : ι) (v : eig a i = 0) :
    Block.tile a b (Block.leak H E D) i j = 0 := by
  simp only [Block.tile,Block.leak,← Matrix.mul_assoc,null_basis a h e l i v,Matrix.zero_mul]

include h d z in
/-- The reversed leakage block vanishes on the singular right axis. -/
lemma null_right (i j : ι) (v : eig b j = 0) :
    Block.tile a b (Block.leak H D E)ᴴ i j = 0 := by
  have g := congrArg Matrix.conjTranspose (null_left (D:=E) b a h d z j i v)
  simp only [Block.tile,conjTranspose_mul,(orth _ _).star,conjTranspose_zero,
    Matrix.mul_assoc] at g ⊢
  exact g

end Harmonic
end

/-! costweighted.tex eq:deduct, the two-by-two positive form. -/
namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Real

variable {x y c : ℝ}

/-- k, g and j₀ at a=1.369. -/
def rateK : ℝ := 2000 / 1369
/-- Coefficient of the inverse trace cost. -/
def rateG : ℝ := 738 / 1000
/-- Coefficient for the signed interaction correction. -/
def rateJ : ℝ := rateG * (rateK - 1)
/-- Excess slope as a function of the sum of eigenvalue ratios. -/
def slope (z : ℝ) := 1 + 2/z - rateK

/-- Evaluate a positive binary quadratic form on two vectors using their Gram data. -/
lemma two_form {A B C P Q R : ℝ}
    (u : 0 ≤ A+C) (v : B^2 ≤ A*C) (p : 0 ≤ P) (q : 0 ≤ Q) (r : R^2 ≤ P*Q) :
    0 ≤ A*P+C*Q+2*B*R := by
  have a : 0 ≤ A := by
    by_contra! h
    have w : 0 < C := by linarith only [u,h]
    exact (mul_neg_of_neg_of_pos h w).not_ge ((sq_nonneg _).trans v)
  have c : 0 ≤ C := by
    by_contra! h
    have w : 0 < A := by linarith only [u,h]
    exact (mul_neg_of_pos_of_neg w h).not_ge ((sq_nonneg _).trans v)
  have t := mul_le_mul v r (sq_nonneg _) (mul_nonneg a c)
  have k : -(2*B*R) ≤ A*P+C*Q := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg a p) (mul_nonneg c q))
    linarith only [t,sq_nonneg (A*P-C*Q)]
  linarith only [k]

/-- The coefficient matrix for the chosen price has nonnegative trace. -/
lemma rate_trace {u v : ℝ} (t : 2 ≤ u+v) :
    0 ≤ (rateG*u-slope (u+v)) + (rateG*v-slope (u+v)) := by
  have w : 2/(u+v) ≤ 1 := (div_le_iff₀ (by linarith only [t])).mpr (by linarith only [t])
  unfold rateG slope rateK
  linarith only [w,t]

/-! Exact nonnegative determinant at the paper’s rational price. -/

/-- Verify the determinant condition for the weighted quadratic estimate. -/
lemma rate_det {u v : ℝ} (t : 2 ≤ u+v) (w : u*v = 1) :
    (slope (u+v)-rateJ)^2 ≤ (rateG*u-slope (u+v)) * (rateG*v-slope (u+v)) := by
  rw [← sub_nonneg,show ∀ r : ℝ, (rateG*u-r)*(rateG*v-r)-(r-rateJ)^2 =
    rateG^2*(u*v)-rateG*(u+v)*r+2*r*rateJ-rateJ^2 by intro; ring,w]
  generalize u+v = z at *
  have h : 0 < z := by linarith only [t]
  have e : z*(rateG^2*1-rateG*z*slope z+2*slope z*rateJ-rateJ^2) =
      rateJ*(z-2)^2 := by
    unfold slope rateJ
    field_simp
    unfold rateK rateG
    ring
  apply nonneg_of_mul_nonneg_right _ h
  rw [e]
  exact mul_nonneg (by norm_num [rateJ,rateG,rateK]) (sq_nonneg _)

/-- The two spectral ratios are reciprocal and their sum is at least two. -/
lemma ratio_eq (p : 0 < x) (q : 0 < y) :
    x⁻¹*y*(x*y⁻¹) = 1 ∧ 2 ≤ x⁻¹*y+x*y⁻¹ := by
  constructor
  · field_simp
  · field_simp
    linarith only [sq_nonneg (x-y)]

/-- Express harmonic distance through the slope of the ratio sum. -/
lemma rate_gap (p : 0 < x) (q : 0 < y) :
    gap x y = (rateK + slope (x⁻¹*y+x*y⁻¹))*(x-y)^2 := by
  have r : rateK + slope (x⁻¹*y+x*y⁻¹) = (x+y)^2/(x^2+y^2) := by
    unfold slope
    field_simp
    ring
  rw [r,div_mul_eq_mul_div]
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm,gap_eq]
  ring

end Harmonic

/-! Spectral entry estimate including both singular axes. -/
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

section
variable {x y : ℝ} (L R U : Op ι)

omit [DecidableEq ι] in
/-- Bound one spectral contribution including both zero eigenvalue cases (eq:deduct). -/
lemma entry (p : 0 ≤ x) (q : 0 ≤ y) (m : x = 0 → L = 0) (n : y = 0 → R = 0)
    (k : R-L = (x-y) • U) :
    gap x y * sqF U ≤ rateK*sqF (R-L) + rateG*(x⁻¹*y*sqF L+x*y⁻¹*sqF R) +
      rateJ*(sqF (R-L)-sqF R-sqF L) := by
  have f : sqF (R-L) = (x-y)^2*sqF U := by rw [k,Block.sq_scale]
  rcases p.eq_or_lt with a|a
  · have s := m a.symm
    have t : gap x y = (x-y)^2 := by simp [gap,kernel,← a]
    rw [t,← f]
    simp only [s,sub_zero,← a,_root_.inv_zero,zero_mul,add_zero,sub_self,rateK]
    rw [show sqF (0 : Op ι) = 0 by simp [sqF,dot,tr]]
    linarith only [sqF_nn R]
  rcases q.eq_or_lt with b|b
  · have s := n b.symm
    have t : gap x y = (x-y)^2 := by simp [gap,kernel,← b]
    rw [t,← f]
    simp only [s,zero_sub,Block.neg_sq,← b,_root_.inv_zero,mul_zero,zero_mul,add_zero,rateK]
    rw [show sqF (0 : Op ι) = 0 by simp [sqF,dot,tr]]
    linarith only [sqF_nn L]
  obtain ⟨t,w⟩ := ratio_eq a b
  have c := two_form (rate_trace w) (rate_det w t) (sqF_nn L) (sqF_nn R) (HS.cs R L
    |>.trans_eq (mul_comm _ _))
  rw [rate_gap a b,mul_assoc,← f,diff]
  linarith only [c]

end

/-! Sum the sharpened estimate over all spectral tiles. -/
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

section
variable (l : E*X = E*H*E) (m : X*E = E*H*E)
  (z : D*Y = D*H*D) (w : Y*D = D*H*D)

section
variable (k : Link a b Q)

include k

/-- Sum the weighted entry bounds over two spectral bases. -/
lemma sum_entries (T L R : Op ι) (p : X*T-T*Y = R-L)
    (q : ∀ i j, eig a i = 0 → Block.tile a b L i j = 0)
    (r : ∀ i j, eig b j = 0 → Block.tile a b R i j = 0) :
    Q.avg (fun u => sqF (image a Q u*T-T*image b Q u)) ≤
      rateK*sqF (R-L) + rateG*(Block.fee a Y L + Block.fee b X Rᴴ) +
      rateJ*(sqF (R-L)-sqF R-sqF L) := by
  rw [distance_sum a b Q k,← Block.resolve a b (R-L),← Block.resolve a b R,
    ← Block.resolve a b L,fee_rev]
  have f := Block.weighted a b L (fun i => (eig a i)⁻¹) (eig b)
  have g := Block.weighted a b R (eig a) (fun i => (eig b i)⁻¹)
  rw [act_eig] at f g
  unfold Block.fee Block.pinv
  rw [← f,← g]
  simp only [← sum_sub_distrib,← sum_add_distrib,Finset.mul_sum,tile_sub]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have c := tile_comm a b T i j
  rw [p,tile_sub] at c
  exact entry _ _ _ (eig_nonneg a i) (eig_nonneg b j) (q i j) (r i j) c

include h e d l m z in
/-- Apply the weighted estimate to the matching block and keep the signed interaction. -/
theorem same_bound :
    same a b Q E D ≤ rateK*sqF (matchOp H E D) + rateG*burden a b H E D +
      rateJ*interaction H E D := by
  have r : X*(E*D)-(E*D)*Y = matchOp H E D := by
    rw [← Matrix.mul_assoc,m,Matrix.mul_assoc E D Y,z,matchOp]
    simp only [Matrix.mul_assoc]
  have c := match_difference e d h.posSemidef.isHermitian.eq
  have g := sum_entries a b Q k (E*D) _ _ (r.trans c)
    (null_left a b h e l) (null_right a b h d z)
  rw [conjTranspose_conjTranspose] at g
  rw [same,c,burden,interaction]
  simp only [diff] at g ⊢
  linarith only [g]

end

/-! costweighted.tex eq:deduct with the exact rational weights, per matched label. -/

/-- Combine the two signed estimates at the selected rational coefficients. -/
lemma deduction {A M D F W B L U : ℝ} (p : 0 ≤ A) (q : 0 ≤ L) (v : 0 ≤ D)
    (c : L = 2*D-A-M) (t : W+B ≤ U)
    (r : 2*(251/1000)*W ≤ (251/1000)^2*A + L)
    (s : 2*(251/1000)*W ≤ (251/1000)^2*A + L + 2*B)
    (g : F ≤ rateK*M + rateG*W + rateJ*B) :
    827/1000*(F+A) + 346/1000*A + 654/1000*L ≤ 2417/1000*D + (1/3)*U := by
  unfold rateJ rateG rateK at g
  linarith only [p,q,v,c,t,r,s,g]

include h e d l m z w in
/-- Obtain the joint deduction for a single matched label. -/
theorem deducted (k : Link a b Q) :
    827/1000*(same a b Q E D+ends H E D) + 346/1000*ends H E D +
      654/1000*spare H E D ≤ 2417/1000*delta H E D + (1/3)*offset H E D := by
  have g := alternatives a b h e d l m z w (r:=251/1000) (by norm_num)
  exact deduction (add_nonneg (sqF_nn _) (sqF_nn _)) (spare_nn h e d) (sqF_nn _) rfl
    (offset_lb a b h e d l m z w) g.1 g.2 (same_bound a b Q h e d l m z k)

end

/-! Condition on x and price both spreads together. -/
section
open Real

variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)

section

/-- Mean trace offset over independent directions and all letters. -/
def relief (H : Op ι) := p.E fun j => p.E fun l =>
  ∑ i, offset H ((T j).E i) ((T l).E i)

variable (k : ∀ j, Rule Q h (T j))
  (r : ∀ j l, Link (pinch_pos (T j) h) (pinch_pos (T l) h) Q)
include k r

/-- Sum the matched label deductions and take the conditional expectation. -/
lemma local_deduction :
    827/1000*(2*Q.avg (stackVar Q h p T)) + 346/1000*avglost p T H +
      654/1000*reserve p T H ≤ 2417/1000*avgfull p T H + (1/3)*relief p T H := by
  rw [pair_stack]
  simp only [avglost,reserve,avgfull,relief,← Draw.scale,← Draw.add]
  refine p.mono fun j => p.mono fun l => ?_
  simp only [Block.lost,Block.full,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [pair_eq Q h _ _ (k j) (k l)]
  exact deducted _ _ Q h (orth (T j) i) (orth (T l) i)
    (pinch_left _ _ _) (pinch_right _ _ _) (pinch_left _ _ _) (pinch_right _ _ _) (r j l)

/-- Pay for conditional variance and local mismatch jointly with the trace offset. -/
theorem local_joint :
    Q.avg (scatter Q h p T) + Q.avg (gapCost Q h p T) ≤
      2417/1000*avgfull p T H + (1/3)*relief p T H := by
  have c := Grid.mono Q.toGrid (combined_cap Q h p T)
  rw [Grid.add,Grid.add,Grid.mul] at c
  linarith only [c,local_deduction Q h p T k r,side_cap Q h p T k,side_second Q h p T k]

end

/-! costweighted.tex. Half the average deduction is the D minus L drift. -/

include h in
/-- Compute the average offset using the difference between sampled and mean actions
(sec:weighted). -/
lemma relief_eq : relief p T H = 2*(p.E (fun j => ∑ i, tr (H*(T j).E i*H*(T j).E i)) -
    ∑ i, tr (H*(M₀).E i*H*(M₀).E i)) := by
  have g (i : F) := two_draws p (fun j => sandwich h ((T j).E i))
  have w (U V : Op ι) : sandwich h U - sandwich h V = sandwich h (U-V) := by
    simp only [sandwich,Matrix.mul_sub,Matrix.sub_mul]
  have v (i : F) :
      mix p.w (fun j => sandwich h ((T j).E i)) = sandwich h ((M₀).E i) := by
    simp only [sandwich,m_left,m_right,Leakage.avg]
  simp only [relief,Draw.sum,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have s (l j : A) : ((T l).E i - (T j).E i)ᴴ = (T l).E i - (T j).E i := by
    rw [conjTranspose_sub,(orth _ _).star,(orth _ _).star]
  simpa only [varM,v i,sand_sq h ((M₀).posSemidef i).isHermitian.eq,w,sand_sq h (s _ _),
    sand_sq h (orth _ _).star,offset] using g i

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

include h in
/-- The mean offset is twice the directional correction in the effort bound (sec:weighted). -/
theorem relief_sum : (Pts).E (fun x => relief (S.lines x) (S.P x) H) = 2*drift S H := by
  rw [drift,Matrix.mul_sub,tr_sub,L_pair]
  simp only [relief_eq h,Channel.D,pinch,Matrix.mul_sum,tr_sum,← m_left,mixed_trace,
    Draw.scale,Draw.sub,Scan.M,Matrix.mul_assoc]

end

/-! Joint and marginal estimates for the full scan. -/
variable (P R : Projectors F ι)
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (k : Book Q h S)

include k

/-- Bound the two integrated conditional costs separately by the variance trace. -/
theorem separate :
    Q.avg (intra Q h S) ≤ 4*tr (C₁*H^2) ∧
    Q.avg (selfCost Q h S) ≤ 4*tr (C₁*H^2) := by
  have g := (Pts).mono fun x => scatter_cap Q h (S.lines x) (S.P x) (k.rule x)
    (fun j l => k.pair x j x l)
  have f := (Pts).mono fun x => (gap_cap' Q h (S.lines x) (S.P x) (k.rule x)).trans
    (lost_cap h (S.lines x) (S.P x))
  rw [Draw.scale,delta_average h S] at g f
  unfold intra selfCost
  rw [Grid.draw,Grid.draw]
  constructor <;> linarith only [g,f]

/-- Combine the two costs while retaining the directional correction. -/
theorem joint :
    Q.avg (intra Q h S) + Q.avg (selfCost Q h S) ≤
      2417/1000*(2*tr (C₁*H^2)) + (1/3)*(2*drift S H) := by
  have g := (Pts).mono fun x => local_joint Q h (S.lines x) (S.P x) (k.rule x)
    (fun j l => k.pair x j x l)
  simp only [Draw.add,Draw.scale,delta_average h S,relief_sum h S] at g
  unfold intra selfCost
  rwa [Grid.draw,Grid.draw]

end Harmonic

end Grove
end MIPStar.GapFormal.ScalePrice
