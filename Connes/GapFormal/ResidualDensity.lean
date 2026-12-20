import Connes.GapFormal.GroveRecovery

/-! Dinur/paper/costgrove.tex, costenergy.tex eq:resenergy.
Compress on Bob before taking Alice's partial trace. -/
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

variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

/-- Unnormalized marginal weighted by a remote effect (eq:resenergy). -/
def weightedState (Y : Op κ) := rect v * Yᵀ * (rect v)ᴴ

omit [DecidableEq ι] [DecidableEq κ] in
/-- A trace against the weighted reduced state equals the tensor pairing (eq:resenergy). -/
lemma weighted_trace (X : Op ι) (Y : Op κ) :
    tr (X*weightedState v Y) = pair v X Y := by
  change _ = ip (flat (rect v)) (flat (rect ((X ⊗ₖ Y) *ᵥ v)))
  rw [flat_dot,dot,rect_mul,rotate (rect v)ᴴ,weightedState]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Weighting the reduced state preserves operator order (eq:resenergy). -/
lemma weighted_mono {X Y : Op κ} (h : X ≤ Y) :
    weightedState v X ≤ weightedState v Y := by
  have h' := (sub_nonneg.mpr h).posSemidef.transpose.nonneg
  rw [transpose_sub,sub_nonneg] at h'
  exact pull_le h' _

/-- Alice's reduced density after weighting the other side by W (eq:resenergy). -/
def residual := weightedState v n.W

omit [DecidableEq ι] in
/-- The residual state is positive (eq:resenergy). -/
lemma residual_pos : 0 ≤ residual v n :=
  (n.W_pos.posSemidef.transpose.mul_mul_conjTranspose_same (rect v)).nonneg

omit [DecidableEq ι] in
/-- The residual state is bounded by the original density (eq:resenergy). -/
lemma residual_le : residual v n ≤ density v := by
  simpa only [weightedState,transpose_one,Matrix.mul_one,density,residual] using
    weighted_mono v n.W_le

/-- Mass of the residual state equals the opposite residual pairing (eq:resenergy). -/
lemma residual_mass : tr (residual v n) = pair v 1 n.W := by
  simpa only [Matrix.one_mul] using weighted_trace v (1:Op ι) n.W

omit [Fintype ι] [DecidableEq ι] in
/-- Factor the residual state using the square root of the opposite residual (eq:resenergy). -/
lemma residual_gram :
    let T := rect v * (root n.W_pos)ᵀ
    T*Tᴴ = residual v n := by
  dsimp only
  have e : (root n.W_pos)ᵀᴴ = (root n.W_pos)ᵀ :=
    congrArg Matrix.transpose (root_star n.W_pos)
  rw [conjTranspose_mul,e,← Matrix.mul_assoc,Matrix.mul_assoc (rect v),
    ← transpose_mul,root_sq]
  rfl

/-- Average the two residual masses to recover the mean residual (eq:resenergy). -/
theorem residual_average :
    (tr (residual v n) + tr (residual (reverse v) m))/2 = res₂ v m n := by
  rw [residual_mass,residual_mass,flip_pair,res₂,add_comm]

#print axioms weighted_trace
#print axioms residual_pos
#print axioms residual_le
#print axioms residual_gram
#print axioms residual_average
end Grove
end MIPStar.GapFormal.ScalePrice
