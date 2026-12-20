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
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open Decoder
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
  have g : ip (onlyL v X Y) (onlyR v X Y) = 0 := by
    rw [onlyL,onlyR,ip_adj,conjTranspose_kronecker,mulVec_mulVec,← mul_kronecker_mul,
      (Moving.orth_complement r).star,Matrix.sub_mul,Matrix.one_mul,r.sq,sub_self,
      kronecker_zero,zero_mulVec]
    simp [ip]
  rw [g,mul_zero,add_zero]

/-- The right matching projector fixes the right contribution (eq:cutoff). -/
lemma stays (r : Orth Y) : (BR).op Y *ᵥ onlyR v X Y = onlyR v X Y := by
  change ((1:Op ι) ⊗ₖ Y) *ᵥ (((X-1) ⊗ₖ Y) *ᵥ v) = _
  rw [mulVec_mulVec,← mul_kronecker_mul,Matrix.one_mul,r.sq]; rfl

#print axioms bound_L
#print axioms bound_R
#print axioms separated
#print axioms stays
end Grove
end MIPStar.GapFormal.ScalePrice
