import Connes.Dinur.BridgeJoin.Game
import Connes.Dinur.BridgeWalsh.Norm
import Connes.GapFormal.Draw
import Connes.GapFormal.Exposure

/-! Dinur/paper/costprices.tex, eq:0628. The two displacements have
orthogonal exterior components. Only the overlap contributes to the cross term. -/
noncomputable section

namespace MIPStar.GapFormal.Image
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Matrix Finset
open scoped MatrixOrder Kronecker
set_option maxHeartbeats 1000000

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A self-adjoint idempotent, without a choice of basis. -/
structure Orth (P : Op ι) : Prop where
  star : Pᴴ = P
  sq : P * P = P

namespace Orth
variable {P Q : Op ι} (h : Orth P) (g : Orth Q) (v w : ι → ℂ)
include h

/-- Applying the same projection twice has no additional effect. -/
lemma applied : P *ᵥ (P *ᵥ v) = P *ᵥ v := by rw [mulVec_mulVec,h.sq]

/-- Move a projection across the real inner product and use idempotence. -/
lemma inner : ip (P *ᵥ v) (P *ᵥ w) = ip v (P *ᵥ w) := by
  rw [ip_adj,h.star,h.applied]

/-- The projected squared norm equals the expectation of the projector. -/
lemma energy : BridgeJoin.sq (P *ᵥ v) = ip v (P *ᵥ v) := h.inner v v

/-- Subtract projected energy to obtain the squared norm of the complementary component. -/
lemma complement : BridgeJoin.sq (v-P *ᵥ v) =
    BridgeJoin.sq v - BridgeJoin.sq (P *ᵥ v) := by
  rw [sq_sub,h.energy]
  ring

/-- Orthogonal projection contracts the squared norm. -/
lemma contract : BridgeJoin.sq (P *ᵥ v) ≤ BridgeJoin.sq v :=
  sub_nonneg.mp ((sq_nonnegative _).trans_eq (h.complement v))

/-- An inner product against a fixed vector sees only the projection of the other argument. -/
lemma reduce (hv : P *ᵥ v = v) : ip v (P *ᵥ w) = ip v w := by
  rw [ip_adj',h.star,hv]

/-- Tensor products preserve orthogonal projections. -/
lemma tensor {S : Op κ} (f : Orth S) : Orth (P ⊗ₖ S) :=
  ⟨by rw [conjTranspose_kronecker,h.star,f.star],
    by rw [← mul_kronecker_mul,h.sq,f.sq]⟩

include g in
/-- The product of commuting projections is an orthogonal projection. -/
lemma joint (hc : P * Q = Q * P) : Orth (P * Q) := by
  refine ⟨by rw [conjTranspose_mul,g.star,h.star,hc],?_⟩
  rw [← Matrix.mul_assoc,Matrix.mul_assoc P Q P,← hc,← Matrix.mul_assoc,h.sq,
    Matrix.mul_assoc,g.sq]

omit h in
/-- The identity is an orthogonal projection. -/
lemma identity [DecidableEq ι] : Orth (1 : Op ι) :=
  ⟨conjTranspose_one,Matrix.one_mul _⟩

/- Inner products between vectors on opposite images live in the joint image. -/
include g in
/-- The joint projection preserves the cross term of vectors in the respective ranges. -/
lemma cross (hc : P * Q = Q * P) (hv : P *ᵥ v = v) (hw : Q *ᵥ w = w) :
    ip ((P*Q) *ᵥ v) ((P*Q) *ᵥ w) = ip v w := by
  rw [(h.joint g hc).inner,← mulVec_mulVec,hw,h.reduce v w hv]

end Orth

variable {X Y A B J : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} {price : J → Penalty} (S : Exposure G price ι κ)

namespace Exposure

/-- Projection onto the tensor product of both local image spaces. -/
def both (x : X) (y : Y) : Op (ι × κ) := (S.P x).cut ⊗ₖ (S.Q y).cut

/-- The simultaneous range cut is an orthogonal projection. -/
lemma orth (x : X) (y : Y) : Orth (S.both x y) :=
  Orth.tensor ⟨(S.P x).hermitian,(S.P x).twice⟩ ⟨(S.Q y).hermitian,(S.Q y).twice⟩

/-- Each exposed question pair has nonnegative charge. -/
lemma nonneg (x : X) (y : Y) : 0 ≤ S.D x y :=
  (add_nonneg (sq_nonnegative _) (sq_nonnegative _)).trans (S.cost x y).full

/-- Projecting both displacements preserves their mutual inner product. -/
lemma exterior (x : X) (y : Y) :
    let R := S.both x y
    let a := S.z x y - S.u x
    let b := S.z x y - S.v y
    ip (R *ᵥ a) (R *ᵥ b) = ip a b := by
  let P := (S.P x).cut ⊗ₖ (1 : Op κ)
  let Q := (1 : Op ι) ⊗ₖ (S.Q y).cut
  have hp : Orth P := Orth.tensor ⟨(S.P x).hermitian,(S.P x).twice⟩ Orth.identity
  have hq : Orth Q := Orth.tensor Orth.identity ⟨(S.Q y).hermitian,(S.Q y).twice⟩
  have e : P * Q = S.both x y := by
    simp only [P,Q,both,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have f : Q * P = S.both x y := by
    simp only [P,Q,both,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have hz : (P * Q) *ᵥ S.z x y = S.z x y := e ▸ S.fix_z x y
  have hz' : (Q * P) *ᵥ S.z x y = S.z x y := f ▸ S.fix_z x y
  have pa : P *ᵥ S.z x y = S.z x y := by
    rw [← hz,← mulVec_mulVec,hp.applied]
  have qb : Q *ᵥ S.z x y = S.z x y := by
    rw [← hz',← mulVec_mulVec,hq.applied]
  dsimp only
  rw [← e]
  apply hp.cross hq _ _ (e.trans f.symm)
  · rw [mulVec_sub,pa,show P *ᵥ S.u x = S.u x from S.fix_u x]
  · rw [mulVec_sub,qb,show Q *ᵥ S.v y = S.v y from S.fix_v y]

end Exposure

end MIPStar.GapFormal.Image

/-! Dinur/paper/costexpose.tex, lem:exposed. The remaining analytic
claim concerns local projective measurements and vector-valued functions. -/
namespace MIPStar.GapFormal.Signal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Image Finset Matrix
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 1200000

variable {X Y A B J : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B} {price : J → Penalty}
  {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- Loss on the question-dependent vector at the actual verifier. -/
def loss (S : Exposure G price U V) (x : X) (y : Y) :=
  event (S.z x y) (S.P x).toProjectors (S.Q y).toProjectors (reject G x y)

/-- Prefix transfer in costtranscript.tex uses the two parts of D separately. The changes to U
and V are charged using the same finite quadrature. -/
def Separate (S : Exposure G price U V) : Prop :=
  ∀ x y, ∃ a b, S.D x y = a+b ∧
    Cost price (BridgeJoin.sq (S.z x y-S.u x))
      (BridgeJoin.sq (S.both x y *ᵥ (S.z x y-S.u x))) a ∧
    Cost price (BridgeJoin.sq (S.z x y-S.v y))
      (BridgeJoin.sq (S.both x y *ᵥ (S.z x y-S.v y))) b

/-- The two realized refinements satisfy the separate vector cost bounds. -/
theorem separate {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : X → Op ι} {N : Y → Op κ} {e : X → A → Op ι} {f : Y → B → Op κ}
    (L : Refinement M e (leftLaw G) price) (R : Refinement N f (rightLaw G) price)
    (ψ : ι × κ → ℂ) : Separate (expose L R ψ) := by
  intro x y
  have hm : 0 ≤ M x := (posSemidef_conjTranspose_mul_self _).nonneg.trans_eq
    (L.exact_gram x)
  have hn : 0 ≤ N y := (posSemidef_conjTranspose_mul_self _).nonneg.trans_eq
    (R.exact_gram y)
  refine ⟨pair ψ (M x) (R.D y x),pair ψ (L.D x y) (N y),rfl,?_⟩
  simp only [Exposure.both,expose,← Matrix.sub_mulVec,← tensor_sub_l,← tensor_sub_r,
    mulVec_mulVec,← mul_kronecker_mul,L.fixed,R.fixed,sq_factor,L.exact_gram,R.exact_gram]
  exact ⟨R.right ψ x y hm,L.left ψ x y hn⟩

end MIPStar.GapFormal.Signal

/-! Joint charge for the distance
between question-dependent vectors, including the checked logarithmic price. -/
namespace MIPStar.GapFormal.Image
open Connes.Dinur Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Matrix Finset Real
set_option maxHeartbeats 1100000

variable {J : Type} {price : J → Penalty} {d i D : ℝ}

/-- The price of one unit each of full and projected displacement. -/
def separationPrice := Penalty.joint (1256/1000) (by norm_num)

/-- The integrated fee for separation is at most one. -/
lemma separation_fee : separationPrice.fee ≤ 1 := by
  rw [separationPrice,Penalty.joint_fee]
  have h := sum_le_exp_of_nonneg (x := 250/157) (by norm_num) 11
  norm_num [sum_range_succ,Nat.factorial] at h
  have u : log (1256/1000 / (1256/1000 - 1)) ≤ 250/157 := by
    rw [log_le_iff_le_exp (by norm_num)]
    linarith only [h]
  linarith only [u]

/-- The separation price bounds full plus projected cost by 1.256 times the charge. -/
lemma Cost.separation (h : Cost price d i D) (hc : separationPrice ∈ Set.range price) :
    d+i ≤ 1256/1000*D := by
  obtain ⟨k,hk⟩ := hc
  have t := h.joint k 1 zero_le_one
  rw [hk,mul_one] at t
  simpa only [separationPrice,Penalty.joint,one_mul] using t separation_fee

/-- The individual image price bounds the projected cost by half the charge. -/
lemma Cost.half (h : Cost price d i D) (hc : Penalty.projected ∈ Set.range price) :
    i ≤ D/2 := by
  obtain ⟨k,hk⟩ := hc
  have t := h.joint k 2 (by norm_num)
  rw [hk,Penalty.half] at t
  norm_num [Penalty.projected] at t
  linarith only [t]

/-- Real inner products distribute over addition on the right. -/
lemma ip_add_r {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    ip x (y+z) = ip x y + ip x z := by simp only [ip,dotProduct_add,Complex.add_re]

/-- Real inner products distribute over addition on the left. -/
lemma ip_add_l {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    ip (x+y) z = ip x z + ip y z := by rw [ip_sym,ip_add_r,ip_sym z x,ip_sym z y]

/-- Expand the squared norm of the sum with its real cross term. -/
lemma sq_plus {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    BridgeJoin.sq (x+y) = BridgeJoin.sq x + BridgeJoin.sq y + 2*ip x y := by
  rw [← ip_self,ip_add_l,ip_add_r,ip_add_r,ip_sym y x,ip_self,ip_self]
  ring

variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} (S : Exposure G price ι κ)

/-- The exterior contributes its norm only once. -/
theorem Exposure.separation (hc : separationPrice ∈ Set.range price) (x : X) (y : Y) :
    BridgeJoin.sq (S.u x - S.v y) ≤ 1256/1000*S.D x y := by
  let R := S.both x y
  let a := S.z x y - S.u x
  let b := S.z x y - S.v y
  have h : 0 ≤ BridgeJoin.sq (R *ᵥ a + R *ᵥ b) := sq_nonnegative _
  have hp : ip (R *ᵥ a) (R *ᵥ b) = ip a b := S.exterior x y
  have e : S.u x - S.v y = b-a := by unfold a b; abel
  rw [sq_plus,hp] at h
  rw [e,sq_sub,ip_sym b a]
  refine le_trans ?_ ((S.cost x y).separation hc)
  change _ ≤ BridgeJoin.sq a + BridgeJoin.sq b +
    (BridgeJoin.sq (R *ᵥ a) + BridgeJoin.sq (R *ᵥ b))
  linarith only [h]

end MIPStar.GapFormal.Image

/-! Dinur/paper/costexpose.tex, eq:nu, and costprices.tex, eq:0628.
A common center under two independent and potentially unequal marginals. -/
namespace MIPStar.GapFormal.Signal
open Connes.Dinur Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh Image Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1000000

namespace Draw

variable {X Y ι : Type} [Fintype X] [Fintype Y] (p : Draw X) (q : Draw Y)
  (f : X → ι → ℂ) (g : Y → ι → ℂ)

/-- Real-weighted sum on the complex Hilbert space. -/
def mean := ∑ x, p.w x • f x

/-- Midpoint of the two unconditional means. -/
def center := (1/2:ℝ) • (p.mean f + q.mean g)

variable [Fintype ι]

/-- Mean square distance of a vector family from a proposed center. -/
def spread (v : ι → ℂ) := p.E fun x => N₂ (f x - v)

/-- Average of the two marginal spreads about the same vector. -/
def variation (v : ι → ℂ) := (p.spread f v + q.spread g v)/2

/-- A fixed left vector pairs linearly with the mean. -/
lemma mean_ip (v : ι → ℂ) : ip v (p.mean f) = p.E (fun x => ip v (f x)) := by
  simp only [E,mean,ip_sum_r,ip_smul_r]

/-- A fixed right vector pairs linearly with the mean. -/
lemma ip_mean (v : ι → ℂ) : ip (p.mean f) v = p.E (fun x => ip (f x) v) := by
  rw [ip_sym,p.mean_ip]
  exact p.cong fun x => ip_sym ..

/-- Expand the spread into the raw moment, center norm and cross term. -/
lemma spread_eq (v : ι → ℂ) :
    p.spread f v = p.E (fun x => N₂ (f x)) + N₂ v - 2*ip (p.mean f) v := by
  simp only [spread,sq_sub,p.sub,p.add,p.const,p.scale,ip_mean]

/-- A marginal spread is nonnegative. -/
lemma spread_nn (v : ι → ℂ) : 0 ≤ p.spread f v := p.nn fun _ => sq_nonnegative _

/-- The joint variation is nonnegative. -/
lemma variation_nn (v : ι → ℂ) : 0 ≤ p.variation q f g v :=
  div_nonneg (add_nonneg (p.spread_nn f v) (q.spread_nn g v)) (by norm_num)

/-- The squared norm of the mean is bounded by the mean squared norm. -/
lemma jensen : N₂ (p.mean f) ≤ p.E (fun x => N₂ (f x)) := by
  have h := p.spread_nn f (p.mean f)
  rw [spread_eq,ip_self] at h
  linarith only [h]

/-- Exact polarization at any center, in particular the chosen mean. -/
theorem polarize (v : ι → ℂ) :
    p.variation q f g v =
      (p.E (fun x => N₂ (f x)) + q.E (fun y => N₂ (g y)))/2 -
      N₂ (p.center q f g) + N₂ (p.center q f g - v) := by
  rw [variation,spread_eq,spread_eq,sq_sub,center,ip_smul_l,ip_add_l]
  ring

/-- Decompose the two raw moments into center energy and common variation. -/
theorem center_eq :
    N₂ (p.center q f g) + p.variation q f g (p.center q f g) =
      (p.E (fun x => N₂ (f x)) + q.E (fun y => N₂ (g y)))/2 := by
  rw [polarize,sub_self,show N₂ (0 : ι → ℂ) = 0 by simp [BridgeJoin.sq]]
  ring

/-- Independence enters exactly once in the inner product of the two means. -/
theorem independent :
    2*p.variation q f g (p.center q f g) ≤
    p.E (fun x => q.E (fun y => N₂ (f x - g y))) := by
  have h := p.center_eq q f g
  rw [center,sq_scale,sq_plus] at h
  have e : p.E (fun x => q.E (fun y => N₂ (f x - g y))) =
      p.E (fun x => N₂ (f x)) + q.E (fun y => N₂ (g y)) - 2*ip (p.mean f) (q.mean g) := by
    simp only [sq_sub,q.sub,q.add,q.scale,q.const,p.sub,p.add,p.scale,p.const,
      ← q.mean_ip,p.ip_mean]
  rw [e]
  have b := sq_nonnegative (p.mean f - q.mean g)
  rw [sq_sub] at b
  unfold center
  linarith only [h,b]

end Draw
end MIPStar.GapFormal.Signal
