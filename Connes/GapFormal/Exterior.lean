import Connes.GapFormal.Exposure
import Connes.Dinur.BridgeWalsh.Norm

/-! Dinur/paper/costprices.tex, eq:0628. The two displacements have
orthogonal exterior components. Only the overlap contributes to the cross term. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Matrix Finset
open scoped MatrixOrder Kronecker
set_option maxHeartbeats 1000000

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A self-adjoint idempotent, without a choice of basis (eq:0628). -/
structure Orth (P : Op ι) : Prop where
  star : Pᴴ = P
  sq : P * P = P

namespace Orth
variable {P Q : Op ι} (h : Orth P) (g : Orth Q) (v w : ι → ℂ)
include h

/-- Applying the same projection twice has no additional effect (eq:0628). -/
lemma applied : P *ᵥ (P *ᵥ v) = P *ᵥ v := by rw [mulVec_mulVec,h.sq]

/-- Move a projection across the real inner product and use idempotence (eq:0628). -/
lemma inner : ip (P *ᵥ v) (P *ᵥ w) = ip v (P *ᵥ w) := by
  rw [ip_adj,h.star,h.applied]

/-- The projected squared norm equals the expectation of the projector (eq:0628). -/
lemma energy : BridgeJoin.sq (P *ᵥ v) = ip v (P *ᵥ v) := h.inner v v

/-- Subtract projected energy to obtain the squared norm of the complementary component
(eq:0628). -/
lemma complement : BridgeJoin.sq (v-P *ᵥ v) =
    BridgeJoin.sq v - BridgeJoin.sq (P *ᵥ v) := by
  rw [sq_sub,h.energy]
  ring

/-- Orthogonal projection contracts the squared norm (eq:0628). -/
lemma contract : BridgeJoin.sq (P *ᵥ v) ≤ BridgeJoin.sq v :=
  sub_nonneg.mp ((sq_nonnegative _).trans_eq (h.complement v))

/-- An inner product against a fixed vector sees only the projection of the other argument
(eq:0628). -/
lemma reduce (hv : P *ᵥ v = v) : ip v (P *ᵥ w) = ip v w := by
  rw [ip_adj',h.star,hv]

/-- Tensor products preserve orthogonal projections (eq:0628). -/
lemma tensor {S : Op κ} (f : Orth S) : Orth (P ⊗ₖ S) :=
  ⟨by rw [conjTranspose_kronecker,h.star,f.star],
    by rw [← mul_kronecker_mul,h.sq,f.sq]⟩

include g in
/-- The product of commuting projections is an orthogonal projection (eq:0628). -/
lemma joint (hc : P * Q = Q * P) : Orth (P * Q) := by
  refine ⟨by rw [conjTranspose_mul,g.star,h.star,hc],?_⟩
  rw [← Matrix.mul_assoc,Matrix.mul_assoc P Q P,← hc,← Matrix.mul_assoc,h.sq,
    Matrix.mul_assoc,g.sq]

omit h in
/-- The identity is an orthogonal projection (eq:0628). -/
lemma identity [DecidableEq ι] : Orth (1 : Op ι) :=
  ⟨conjTranspose_one,Matrix.one_mul _⟩

/- Inner products between vectors on opposite images live in the joint image. -/
include g in
/-- The joint projection preserves the cross term of vectors in the respective ranges (eq:0628). -/
lemma cross (hc : P * Q = Q * P) (hv : P *ᵥ v = v) (hw : Q *ᵥ w = w) :
    ip ((P*Q) *ᵥ v) ((P*Q) *ᵥ w) = ip v w := by
  rw [(h.joint g hc).inner,← mulVec_mulVec,hw,h.reduce v w hv]

end Orth

variable {X Y A B J : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} {price : J → Penalty} (S : Exposure G price ι κ)

namespace Exposure

/-- Projection onto the tensor product of both local image spaces (eq:0628). -/
def both (x : X) (y : Y) : Op (ι × κ) := (S.P x).cut ⊗ₖ (S.Q y).cut

/-- The simultaneous range cut is an orthogonal projection (eq:0628). -/
lemma orth (x : X) (y : Y) : Orth (S.both x y) :=
  Orth.tensor ⟨(S.P x).hermitian,(S.P x).twice⟩ ⟨(S.Q y).hermitian,(S.Q y).twice⟩

/-- Each exposed question pair has nonnegative charge (eq:0628). -/
lemma nonneg (x : X) (y : Y) : 0 ≤ S.D x y :=
  (add_nonneg (sq_nonnegative _) (sq_nonnegative _)).trans (S.cost x y).full

/-- Projecting both displacements preserves their mutual inner product (eq:0628). -/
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
#print axioms Orth.cross
#print axioms Exposure.exterior
end MIPStar.GapFormal.Image
