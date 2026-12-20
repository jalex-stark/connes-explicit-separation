import Connes.GapFormal.FlowGamma

/-! costflow.tex eq:Euler. Hermitian part of the common-action gradient. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (T X : Op ι) (V : Action F ι)


omit [Nonempty F] in
/-- Expand the Hermitian part of one letter contribution (eq:Euler). -/
lemma residue_one (v : Valid V) (b : Xᴴ = X) (x : Point F) (l : Line F) (i : F) :
    residue S X V x l i * X + (residue S X V x l i * X)ᴴ =
      letter S x l i * (X*X) + (X*X)*letter S x l i -
      (letter S x l i * (X*X) * letter S x l i +
        letter S x l i * (X*X) * letter S x l i) +
      (errorAt S X V x l i * (errorAt S X V x l i)ᴴ +
        errorAt S X V x l i * (errorAt S X V x l i)ᴴ) := by
  have p := letter_orth S x l i
  simp only [residue,errorAt,conjTranspose_mul,conjTranspose_sub,p.star,v.herm,b,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,p.sq]
  simp only [← Matrix.mul_assoc,p.sq]
  abel

/-- Sum the symmetrized residue over the physical measurements (eq:Euler). -/
lemma residue_two (v : Valid V) (b : Xᴴ = X) :
    agg S (residue S X V)*X + (agg S (residue S X V)*X)ᴴ =
    (2:ℝ) • (X*X-D S (X*X)+gamma S X V) := by
  rw [agg_r,agg_star,← agg_add]
  have g : agg S (fun x l i => letter S x l i*(X*X)) = X*X := by
    rw [← agg_r,agg_letter,Matrix.one_mul]
  have f : agg S (fun x l i => X*X*letter S x l i) = X*X := by
    rw [← agg_l,agg_letter,Matrix.mul_one]
  simp only [agg] at g f
  simp only [agg,Pi.add_apply,residue_one S X V v b,sum_add_distrib,sum_sub_distrib,
    m_add,m_sub,g,f,gamma]
  change X*X+X*X-(D S (X*X)+D S (X*X)) + (gamma S X V + gamma S X V) = _
  rw [two_smul]
  abel

#print axioms residue_two
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
