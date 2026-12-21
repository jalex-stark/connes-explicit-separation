import Connes.GapFormal.Tuned

/-! Dinur/paper/costdirect.tex eq:dualtest. A possibly incomplete
projective measurement on the joint space, indexed by the compared
summaries. The missing projection is failure. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

section
open Connes.Dinur.BridgePath

/-- An orthogonal projective submeasurement. -/
structure Stack (A ι : Type) [Fintype ι] where
  E : A → Op ι
  orth : ∀ a, Orth (E a)
  disjoint : ∀ a b, a ≠ b → E a * E b = 0

namespace Stack
variable {A B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype A]
  (H : Stack A ι) (K : Stack B κ)

/-- Total support of the labeled orthogonal effects. -/
def S := ∑ a, H.E a

/-- The total support fixes each component by left multiplication. -/
lemma one (a : A) : H.S * H.E a = H.E a := by
  rw [S,Matrix.sum_mul,sum_eq_single a,(H.orth a).sq]
  · exact fun b _ hb => H.disjoint b a hb
  · simp

/-- The total support fixes each component by right multiplication. -/
lemma one' (a : A) : H.E a * H.S = H.E a := by
  rw [S,Matrix.mul_sum,sum_eq_single a,(H.orth a).sq]
  · exact fun b _ hb => H.disjoint a b (Ne.symm hb)
  · simp

/-- The sum of pairwise orthogonal projections is a projection. -/
theorem total : Orth H.S where
  star := by simp only [S,conjTranspose_sum,(H.orth _).star]
  sq := by
    change H.S * (∑ a, H.E a) = _
    simp only [Matrix.mul_sum,H.one]
    rfl

/-- The sum of label energies is the energy in the total support. -/
lemma energy (v : ι → ℂ) :
    ∑ a, N₂ (H.E a *ᵥ v) = N₂ (H.S *ᵥ v) := by
  rw [H.total.energy,S,sum_mulVec,ip_sum_r]
  exact sum_congr rfl fun a _ => (H.orth a).energy v

/-- The sum of label energies is at most the full squared norm. -/
lemma contraction (v : ι → ℂ) : ∑ a, N₂ (H.E a *ᵥ v) ≤ N₂ v :=
  (H.energy v).trans_le (H.total.contract v)

variable [DecidableEq ι] [DecidableEq κ]

/-- View a complete projective measurement as a family of orthogonal effects. -/
def complete (P : Projectors A ι) : Stack A ι :=
  ⟨P.E,fun a => ⟨proj_star P a,P.proj a⟩,proj_orthogonal P⟩

/-- The support of a complete projective measurement is the identity. -/
lemma complete_S (P : Projectors A ι) : (complete P).S = 1 := P.sum

/-- Place all labeled effects on the left tensor factor. -/
def onLeft : Stack A (ι × κ) where
  E a := H.E a ⊗ₖ (1 : Op κ)
  orth a := (H.orth a).tensor Orth.identity
  disjoint a b h := by
    rw [← mul_kronecker_mul,H.disjoint a b h,zero_kronecker]

/-- Place all labeled effects on the right tensor factor. -/
def onRight : Stack B (ι × κ) where
  E b := (1 : Op ι) ⊗ₖ K.E b
  orth b := Orth.identity.tensor (K.orth b)
  disjoint a b h := by
    rw [← mul_kronecker_mul,K.disjoint a b h,kronecker_zero]

omit [DecidableEq ι] in
/-- The left lift tensors the total support with a right identity. -/
lemma left_S : (H.onLeft (κ:=κ)).S = H.S ⊗ₖ (1 : Op κ) := by
  ext x y
  simp only [S,onLeft,Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]

omit [DecidableEq κ] in
/-- The right lift tensors the total support with a left identity. -/
lemma right_S [Fintype B] : (K.onRight (ι:=ι)).S = (1 : Op ι) ⊗ₖ K.S := by
  ext x y
  simp only [S,onRight,Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]

end Stack

end

/-! Paired and different
summaries are orthogonal parts of simultaneous success. -/
namespace Stack

variable {A ι κ : Type} [Fintype ι] [Fintype κ]
  (H K : Stack A ι)

/-- Opposite-side commutation on a common joint space. -/
def Across := ∀ a b, H.E a*K.E b = K.E b*H.E a

/-- Opposite tensor lifts commute for every pair of labels. -/
lemma tensor_across [DecidableEq ι] [DecidableEq κ] (L : Stack A κ) :
    Across (H.onLeft (κ:=κ)) (L.onRight (ι:=ι)) := by
  intro a b
  simp only [onLeft,onRight,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

variable [Fintype A]

/-- Common support where both families report an outcome. -/
def live := H.S*K.S
/-- Sum of the projections with matching labels. -/
def paired := ∑ a, H.E a*K.E a
/-- Part of the common support with different labels. -/
def miss := live H K - paired H K

/-- Distance using successful readouts on opposite vectors. -/
def dist (u v : ι → ℂ) :=
  ∑ a, N₂ ((H.E a*K.S) *ᵥ u - (H.S*K.E a) *ᵥ v)

namespace Across
variable {H K} (h : H.Across K)
include h

omit [Fintype A] in
/-- Reverse the order of the two commuting families. -/
lemma symm : K.Across H := fun b a => (h a b).symm

/-- Each effect commutes with the opposite total support. -/
lemma lump (a : A) : H.E a*K.S = K.S*H.E a := by
  rw [S,Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun b _ => h a b

/-- The two total supports commute. -/
lemma both : H.S*K.S = K.S*H.S := by
  unfold S
  rw [Matrix.sum_mul,Matrix.mul_sum]
  exact sum_congr rfl fun a _ => h.lump a

/-- Simultaneous success is an orthogonal projection. -/
lemma alive : Orth (live H K) := H.total.joint K.total h.both

/-- The joint effects with equal labels form an orthogonal family. -/
def diagonal {H K : Stack A ι} (h : H.Across K) : Stack A ι where
  E a := H.E a*K.E a
  orth a := (H.orth a).joint (K.orth a) (h a a)
  disjoint a b e := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (H.E a),← h b a,← Matrix.mul_assoc,
      H.disjoint a b e,Matrix.zero_mul,Matrix.zero_mul]

/-- The sum of matching joint effects is a projection. -/
lemma good : Orth (paired H K) := h.diagonal.total

/-- Matching labels lie inside the joint support. -/
lemma supports : live H K*paired H K = paired H K := by
  rw [live,paired,Matrix.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_assoc,← Matrix.mul_assoc K.S,← h.lump,Matrix.mul_assoc (H.E a),
    K.one,← Matrix.mul_assoc,H.one]

/-- The matching projection is unchanged by right multiplication by the joint support. -/
lemma supports' : paired H K*live H K = paired H K := by
  have e := congrArg Matrix.conjTranspose h.supports
  rwa [conjTranspose_mul,h.alive.star,h.good.star] at e

/-- The remaining mismatched outcomes form an orthogonal projection. -/
theorem mismatch : Orth (miss H K) where
  star := by rw [miss,conjTranspose_sub,h.alive.star,h.good.star]
  sq := by
    rw [miss,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,h.alive.sq,h.supports,h.supports',
      h.good.sq,sub_self,sub_zero]

end Across

end Stack

/-! Expand the stack and
separate the matching subspace. This proves the midpoint test directly. -/
namespace Stack.Across

variable {A ι : Type} [Fintype A] [Fintype ι] {H K : Stack A ι}
  (h : H.Across K) (u v : ι → ℂ)

include h

/-- Reduce the cross term at one label to its matching joint effect. -/
lemma stack_cross (a : A) :
    ip ((H.E a*K.S) *ᵥ u) ((H.S*K.E a) *ᵥ v) = ip u ((H.E a*K.E a) *ᵥ v) := by
  rw [ip_adj,conjTranspose_mul,K.total.star,(H.orth a).star,mulVec_mulVec,
    Matrix.mul_assoc,← Matrix.mul_assoc (H.E a),H.one',← Matrix.mul_assoc,← h.lump,
    Matrix.mul_assoc,K.one]

/-- Expand the distance using the two live energies and the matching pairing. -/
theorem dist_eq : H.dist K u v =
    N₂ (live H K *ᵥ u)+N₂ (live H K *ᵥ v)-2*ip u (paired H K *ᵥ v) := by
  have hp (x : ι → ℂ) :
      ∑ a, N₂ ((H.E a*K.S) *ᵥ x) = N₂ (live H K *ᵥ x) := by
    simp only [live,← mulVec_mulVec,H.energy]
  have hq : ∑ a, N₂ ((H.S*K.E a) *ᵥ v) = N₂ (live H K *ᵥ v) := by
    simp only [← h.symm.lump,← mulVec_mulVec,K.energy]
    rw [mulVec_mulVec,← h.both]
    rfl
  simp only [dist,sq_sub,h.stack_cross,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,hp,hq,paired,sum_mulVec,ip_sum_r]

/-- Separate the distance on the matching block from both mismatch energies. -/
theorem blocks : H.dist K u v =
    N₂ (paired H K *ᵥ (u-v))+N₂ (miss H K *ᵥ u)+N₂ (miss H K *ᵥ v) := by
  rw [h.dist_eq,mulVec_sub,sq_sub,h.good.inner,h.mismatch.energy,h.mismatch.energy,
    h.alive.energy,h.alive.energy,h.good.energy,h.good.energy,miss,sub_mulVec,sub_mulVec,
    ip_sub_r,ip_sub_r]
  ring

/-- No commutation is assumed between two readouts on the same side. -/
theorem dualtest :
    2*N₂ (miss H K *ᵥ ((1/2:ℝ) • (u+v))) ≤ H.dist K u v := by
  rw [h.blocks,Matrix.mulVec_smul,mulVec_add,sq_scale,sq_plus]
  have e := sq_nonnegative (miss H K *ᵥ u - miss H K *ᵥ v)
  rw [sq_sub] at e
  linarith only [e,sq_nonnegative (paired H K *ᵥ (u-v))]

/-- At a single vector the distance is twice the mismatch energy. -/
theorem same : H.dist K u u = 2*N₂ (miss H K *ᵥ u) := by
  rw [h.blocks,sub_self,Matrix.mulVec_zero]
  simp [BridgeJoin.sq,two_mul]

end Stack.Across

/-! Dinur/paper/costdirect.tex eq:separate, applied in the joint
space. Split the actual displacement costs into matching and losing
blocks before using the entropy price. -/
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R J : Op ι}
  {z u v : ι → ℂ} {r : ℝ}

/-- A projection commuting with a cut also commutes with its complement. -/
lemma complement_comm (h : P*J = J*P) : P*(1-J) = (1-J)*P := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,h]

omit [DecidableEq ι] in
/-- A cut commutes with the product of two operators commuting with it. -/
lemma joint_comm (h : P*J = J*P) (g : Q*J = J*Q) : P*Q*J = J*(P*Q) := by
  rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,h,Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Estimate the projected endpoint with a weighted correction on the overlap. -/
private lemma projected (h : Orth R) (e : Orth J) (he : R*J = J*R)
    (hz : R *ᵥ z = z) (hr : 0 < r) (u : ι → ℂ) :
    N₂ (J *ᵥ u) ≤ (1+1/r)*N₂ (J *ᵥ z)+N₂ (J *ᵥ (z-u))+r*N₂ (R *ᵥ (J *ᵥ (z-u))) := by
  have hf : R *ᵥ (J *ᵥ z) = J *ᵥ z := by rw [mulVec_mulVec,he,← mulVec_mulVec,hz]
  have a := projected_event h e he hf (t:=r+1) (by linarith) (J *ᵥ u)
  rw [e.applied,e.applied,Moving.weight,add_sub_cancel_right,← mulVec_sub] at a
  linarith only [a]

/-- Separate the matched residual into two local errors and the overlap term. -/
private lemma matched (h : Orth P) (g : Orth Q) (hc : P*Q = Q*P)
    (he : P*J = J*P) (hf : Q*J = J*Q)
    (hu : P *ᵥ (z-u) = z-u) (hv : Q *ᵥ (z-v) = z-v) :
    N₂ ((1-J) *ᵥ (u-v)) ≤
      N₂ ((1-J) *ᵥ (z-u))+N₂ ((1-J) *ᵥ (z-v))+
      N₂ ((P*Q) *ᵥ ((1-J) *ᵥ (z-u))) + N₂ ((P*Q) *ᵥ ((1-J) *ᵥ (z-v))) := by
  let a := (1-J) *ᵥ (z-u)
  let b := (1-J) *ᵥ (z-v)
  have pa : P *ᵥ a = a := by
    unfold a
    rw [mulVec_mulVec,complement_comm he,← mulVec_mulVec,hu]
  have qb : Q *ᵥ b = b := by
    unfold b
    rw [mulVec_mulVec,complement_comm hf,← mulVec_mulVec,hv]
  have hh := sq_nonnegative ((P*Q) *ᵥ a+(P*Q) *ᵥ b)
  rw [sq_plus,h.cross g a b hc pa qb] at hh
  rw [show (1-J) *ᵥ (u-v) = b-a by
    unfold a b
    rw [← mulVec_sub,sub_sub_sub_cancel_left],sq_sub,ip_sym b a]
  change N₂ b+N₂ a-2*ip a b ≤ N₂ a+N₂ b+N₂ ((P*Q) *ᵥ a)+N₂ ((P*Q) *ᵥ b)
  linarith only [hh]

/-- Sum the complementary projection costs using the larger of the two weights. -/
private lemma split_charge (e : Orth J) (he : R*J = J*R)
    (u : ι → ℂ) (r : ℝ) :
    N₂ ((1-J) *ᵥ u)+N₂ (J *ᵥ u)+N₂ (R *ᵥ ((1-J) *ᵥ u))+r*N₂ (R *ᵥ (J *ᵥ u)) ≤
    N₂ u+max 1 r*N₂ (R *ᵥ u) := by
  rw [mulVec_mulVec,complement_comm he,← mulVec_mulVec,
    sub_mulVec,one_mulVec,e.complement]
  have ht := mul_le_mul_of_nonneg_right (le_max_left 1 r)
    (sq_nonnegative ((1-J) *ᵥ (R *ᵥ u)))
  have hu := mul_le_mul_of_nonneg_right (le_max_right 1 r)
    (sq_nonnegative (J *ᵥ (R *ᵥ u)))
  rw [sub_mulVec,one_mulVec,e.complement] at ht
  rw [sub_mulVec,one_mulVec,e.complement,show R *ᵥ (J *ᵥ u) = J *ᵥ (R *ᵥ u) by
    rw [mulVec_mulVec,he,← mulVec_mulVec]]
  linarith only [ht,hu]

/-- Matching plus two losing blocks. Nothing about the correlation of the two prompts is required
in this inequality. -/
theorem separate_blocks (h : Orth P) (g : Orth Q) (hc : P*Q = Q*P)
    (e : Orth J) (he : P*J = J*P) (hf : Q*J = J*Q)
    (hz : (P*Q) *ᵥ z = z) (hu : P *ᵥ u = u) (hv : Q *ᵥ v = v) (hr : 0 < r) :
    N₂ ((1-J) *ᵥ (u-v)) + N₂ (J *ᵥ u) + N₂ (J *ᵥ v) ≤
    2*(1+1/r)*N₂ (J *ᵥ z)+(N₂ (z-u)+N₂ (z-v))+
      max 1 r*(N₂ ((P*Q) *ᵥ (z-u))+N₂ ((P*Q) *ᵥ (z-v))) := by
  have hp : P *ᵥ z = z := by rw [← hz,← mulVec_mulVec,h.applied]
  have hq : Q *ᵥ z = z := by rw [← hz,hc,← mulVec_mulVec,g.applied]
  have ha : P *ᵥ (z-u) = z-u := by rw [mulVec_sub,hp,hu]
  have hb : Q *ᵥ (z-v) = z-v := by rw [mulVec_sub,hq,hv]
  have j := joint_comm he hf
  linarith only [matched h g hc he hf ha hb,projected (h.joint g hc) e j hz hr u,
    projected (h.joint g hc) e j hz hr v,split_charge e j (z-u) r,split_charge e j (z-v) r]

end

/-! Dinur/paper/costdirect.tex eq:separate. The entropy charge
interpolates between the two-vector and single-event costs. -/
section

namespace Support
variable {J : Type} {price : J → Penalty} {x T d i D : ℝ} (h : Support x T)
include h

omit h in
/-- The reciprocal penalty parameter gives the desired loss multiplier. -/
lemma inverse : 1+1/(1/(x*T-1)) = x*T := by
  rw [one_div,one_div,inv_inv]
  ring

/-- The dual penalty is strictly positive under the support condition. -/
lemma positive : 0 < 1/(x*T-1) := div_pos zero_lt_one (sub_pos.mpr h.pos)

omit h in
/-- Combine the separation and support prices to cover the larger image multiplier. -/
lemma covers (ht : Funds price 1 (1/(x*T-1)) T)
    (hs : separationPrice ∈ Set.range price)
    (hd : 0 ≤ d) (c : Cost price d i D) :
    d+max 1 (1/(x*T-1))*i ≤ 2*max (628/1000) (T/2)*D := by
  have he := hd.trans c.full
  rcases le_total 1 (1/(x*T-1)) with e|e
  · rw [max_eq_right e,← one_mul d]
    exact (ht.use c hd).trans (mul_le_mul_of_nonneg_right (by
      linarith only [le_max_right (628/1000) (T/2)]) he)
  · rw [max_eq_left e,one_mul]
    exact (c.separation hs).trans (mul_le_mul_of_nonneg_right (by
      linarith only [le_max_left (628/1000) (T/2)]) he)

end Support

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  (P : Lens A ι) (Q : Lens B κ) (bad : A → B → Bool)

/-- The left image cut commutes with the rejection projection. -/
lemma left_cut_comm : (P.cut ⊗ₖ (1 : Op κ))*losing P Q bad =
    losing P Q bad*(P.cut ⊗ₖ (1 : Op κ)) := by
  unfold losing select
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split
  · simp only [BridgeWalsh.product,← mul_kronecker_mul,P.commute,Matrix.mul_one,Matrix.one_mul]
  · rw [Matrix.mul_zero,Matrix.zero_mul]

/-- The right image cut commutes with the rejection projection. -/
lemma right_cut_comm : ((1 : Op ι) ⊗ₖ Q.cut)*losing P Q bad =
    losing P Q bad*((1 : Op ι) ⊗ₖ Q.cut) := by
  unfold losing select
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split
  · simp only [BridgeWalsh.product,← mul_kronecker_mul,Q.commute,Matrix.mul_one,Matrix.one_mul]
  · rw [Matrix.mul_zero,Matrix.zero_mul]

/-- Sub-event transfer from any chosen summary to the verifier's actual loss. -/
theorem restrict_event {good : A → B → Bool}
    (h : ∀ a b, good a b = true → bad a b = false) (v : ι × κ → ℂ) :
    N₂ (losing P Q bad *ᵥ v) ≤ event v P.toProjectors Q.toProjectors (fun a b => !good a b) := by
  rw [losing_eq,event,event]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  have h₁ := h a b
  have h₂ := pair_nn v (P.pos a) (Q.pos b)
  cases he : good a b <;> simp [he] at h₁ ⊢
  · split <;> first | assumption | exact le_rfl
  · simp [h₁]

end

/-! Realize a comparison of
two local summaries by grouping the fine answers of the same lenses. -/
namespace Stack

variable {A B L ι κ : Type} [Fintype A] [Fintype B] [Fintype L] [DecidableEq L]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (P : Lens A ι) (Q : Lens B κ) (f : A → L) (g : B → L)

/-- Group left outcomes by their reported summary and lift them to the joint space. -/
def readL : Stack L (ι × κ) := (complete (group P.toProjectors f)).onLeft
/-- Group right outcomes by their reported summary and lift them to the joint space. -/
def readR : Stack L (ι × κ) := (complete (group Q.toProjectors g)).onRight

/-- The left summary measurement has full support. -/
lemma readL_S : (readL (κ:=κ) P f).S = 1 := by
  rw [readL,left_S,complete_S,one_kronecker_one]

/-- The right summary measurement has full support. -/
lemma readR_S : (readR (ι:=ι) Q g).S = 1 := by
  rw [readR,right_S,complete_S,one_kronecker_one]

/-- The two summary measurements commute across players. -/
lemma reads : (readL P f).Across (readR Q g) := tensor_across _ _

/-- Both players always return a summary. -/
lemma full : live (readL P f) (readR Q g) = 1 := by
  rw [live,readL_S,readR_S,Matrix.one_mul]

/-- Expand the matching projection as the sum over all agreeing fine outcomes. -/
lemma diagonal_read (a : A) (b : B) :
    paired (readL P f) (readR Q g) * (P.E a ⊗ₖ Q.E b) =
      if f a = g b then P.E a ⊗ₖ Q.E b else 0 := by
  have h (l : L) :
      (readL P f).E l*(readR Q g).E l =
      BridgeHybrid.part P.toProjectors f l ⊗ₖ BridgeHybrid.part Q.toProjectors g l := by
    simp only [readL,readR,onLeft,onRight,complete,BridgeHybrid.group,← mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul]
  rw [paired,Matrix.sum_mul,sum_eq_single (f a)]
  · rw [h,← mul_kronecker_mul,part_mul,part_mul,if_pos rfl]
    by_cases e : f a = g b
    · rw [if_pos e,if_pos e.symm]
    · rw [if_neg e,if_neg (Ne.symm e),kronecker_zero]
  · intro l _ hl
    rw [h,← mul_kronecker_mul,part_mul,if_neg (Ne.symm hl),zero_kronecker]
  · simp

/-- The wrong-summary projection as a subevent of rejection. -/
theorem read_miss :
    miss (readL P f) (readR Q g) = losing P Q (fun a b => decide (f a ≠ g b)) := by
  apply proj_ext (BridgeWalsh.product P.toProjectors Q.toProjectors)
  rintro ⟨a,b⟩
  rw [miss,full,Matrix.sub_mul,Matrix.one_mul,losing,select_apply]
  simp only [BridgeWalsh.product,diagonal_read,decide_eq_true_eq]
  by_cases e : f a = g b <;> simp [e]

end Stack

/-! A comparison of any
summaries imposed on an accepting answer pair is covered by the
actual loss and the common information cost. -/
variable {X Y A B ι κ J L : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype L] [DecidableEq L] {G : Game X Y A B} {price : J → Penalty}
  (S : Exposure G price ι κ) (x : X) (y : Y) (f : A → L) (g : B → L)

namespace Stack

/-- A matching pair of full readouts on two different vectors. -/
def dual := dist (readL (S.P x) f) (readR (S.Q y) g) (S.u x) (S.v y)

/-- Split the dual comparison into the agreeing-vector difference and two rejection energies. -/
theorem dual_blocks :
    let J := losing (S.P x) (S.Q y) (fun a b => decide (f a ≠ g b))
    dual S x y f g = N₂ ((1-J) *ᵥ (S.u x-S.v y)) +
      N₂ (J *ᵥ S.u x) + N₂ (J *ᵥ S.v y) := by
  have e := read_miss (S.P x) (S.Q y) f g
  have hp : paired (readL (S.P x) f) (readR (S.Q y) g) =
      1-losing (S.P x) (S.Q y) (fun a b => decide (f a ≠ g b)) := by
    rw [← e,miss,full,sub_sub_cancel]
  rw [dual,(reads _ _ _ _).blocks,hp,e]

variable {a T : ℝ}

/-- Both displacements are priced together, including the matching block. -/
theorem separate (h : ∀ u v, G.V x y u v = true → f u = g v)
    (ha : Support a T) (ht : Funds price 1 (1/(a*T-1)) T)
    (hs : separationPrice ∈ Set.range price) :
    dual S x y f g / 2 ≤ a*T*Signal.loss S x y + max (628/1000) (T/2)*S.D x y := by
  let P := S.P x
  let Q := S.Q y
  let R := P.cut ⊗ₖ (1 : Op κ)
  let K := (1 : Op ι) ⊗ₖ Q.cut
  let j := fun u v => decide (f u ≠ g v)
  have hp : Orth R := Orth.tensor ⟨P.hermitian,P.twice⟩ Orth.identity
  have hq : Orth K := Orth.tensor Orth.identity ⟨Q.hermitian,Q.twice⟩
  have rk : R*K = S.both x y := by
    simp only [R,K,P,Q,Exposure.both,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have kr : K*R = S.both x y := by
    simp only [R,K,P,Q,Exposure.both,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have hz : (R*K) *ᵥ S.z x y = S.z x y := by rw [rk]; exact S.fix_z ..
  have e := separate_blocks hp hq (rk.trans kr.symm) (losing_orth P Q j)
    (left_cut_comm P Q j) (right_cut_comm P Q j) hz (S.fix_u x) (S.fix_v y) ha.positive
  rw [rk,Support.inverse] at e
  have h₁ : N₂ (losing P Q j *ᵥ S.z x y) ≤ Signal.loss S x y :=
    restrict_event (good:=G.V x y) P Q j (fun u v hv => by simp [j,h u v hv]) _
  have h₂ := Support.covers ht hs (add_nonneg (sq_nonnegative _) (sq_nonnegative _))
    (S.cost x y)
  rw [dual_blocks]
  unfold j P Q at e h₁
  unfold Exposure.both at e
  linarith only [e,h₂,mul_le_mul_of_nonneg_left h₁ (zero_lt_one.trans ha.pos).le]

end Stack

end MIPStar.GapFormal.ScalePrice
