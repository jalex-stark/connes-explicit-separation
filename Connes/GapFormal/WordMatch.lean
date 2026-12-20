import Connes.GapFormal.WordPowers

/-! Dinur/paper/costenergy.tex eq:wordtransfer. Agreement is the
common cross term of words in opposite orders. -/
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

variable (U V : ι × κ → ℂ) (T : Scan F ι) (H : Scan F κ)
local notation "aP" => (primary T)
local notation "bP" => (primary H)

/-- Single-step agreement on the actual product space (eq:wordtransfer). -/
def K := valueOp ((AL).reader T) (primary ((BR).reader H))

/-- The joint agreement operator is positive (eq:wordtransfer). -/
lemma K_pos : 0 ≤ K T H := main_pos _ _ (Actor.opposed _ _ _ _ Actor.apart)
/-- The joint agreement operator is at most the identity (eq:wordtransfer). -/
lemma K_le : K T H ≤ 1 := main_le _ _ (Actor.opposed _ _ _ _ Actor.apart)

/-- Expand joint agreement by point and letter (eq:wordtransfer). -/
lemma K_eq :
    K T H = mix (Pts).w (fun z => ∑ a, (AL).op (aP z a) * (BR).op (bP z a)) := by
  simp only [K,valueOp,Actor.mean_op,primary]

/-- A left action alone pairs with identity on the right (eq:wordtransfer). -/
lemma bare_left (X : Op ι) :
    ip v ((AL).op X *ᵥ v) = pair v X 1 := rfl

/-- Transfer a right factor to its Gram operator in the pairing (eq:wordtransfer). -/
lemma right_factor (X : Op ι) (Y : Op κ) :
    pair ((BR).op Y *ᵥ v) X 1 = pair v X (Yᴴ*Y) := by
  change pair (((1:Op ι) ⊗ₖ Y) *ᵥ v) _ _ = _
  rw [pair_factor,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one]

/-- Transfer a Hermitian left factor into a sandwich in the pairing (eq:wordtransfer). -/
lemma left_factor (X D : Op ι) (h : Dᴴ = D) :
    pair ((AL).op D *ᵥ v) X 1 = pair v (D*X*D) 1 := by
  change pair ((D ⊗ₖ (1:Op κ)) *ᵥ v) _ _ = _
  rw [pair_factor,conjTranspose_one,Matrix.one_mul,Matrix.one_mul,h]

/-- Prove the two-vector cross term bound for the empty word (eq:wordtransfer). -/
lemma at_zero {X : Op ι} (p : 0 ≤ X) (Y : Op κ) :
    2*ip U (((BR).op Y * (AL).op X) *ᵥ V) ≤ pair U X 1 + pair V X (Yᴴ*Y) := by
  let w := (BR).op Y *ᵥ V
  have a := ip_pos ((AL).positive p) (U-w)
  have e : ip w ((AL).op X *ᵥ U) = ip U ((AL).op X *ᵥ w) := by
    rw [ip_sym,ip_adj,((AL).positive p).posSemidef.isHermitian.eq]
  rw [mulVec_sub,ip_sub_l,ip_sub_r,ip_sub_r,e,bare_left,bare_left,right_factor] at a
  rw [← (Actor.apart X Y).eq,← mulVec_mulVec]
  linarith only [a]

#print axioms K_eq
#print axioms at_zero
end Grove
end MIPStar.GapFormal.ScalePrice
