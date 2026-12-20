import Connes.GapFormal.FlowEuler

/-! costreuse.tex, cost of passing one. Unsymmetrized first variation. -/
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


/-- Average sum of squares of the common auxiliary action (sec:reuse). -/
def capOp := agg S fun x _ i => V x i * V x i
/-- Mixed term of the discrepancy and the common action (sec:reuse). -/
def crossOp := agg S fun x l i => errorAt S X V x l i * V x i * X

/-- The averaged sum of squares is at most the identity (sec:reuse). -/
lemma cap_le (v : Valid V) : capOp S V ≤ 1 := by
  simp only [capOp,agg,m_const]
  exact mix_le (Pts).pos (Pts).total _ v.square

omit [Nonempty F] in
/-- Separate the auxiliary square and cross term for one letter (sec:reuse). -/
lemma cross_one (x : Point F) (l : Line F) (i : F) :
    residue S X V x l i * X =
      letter S x l i * (X*X) - X * (V x i * V x i) * X -
      (errorAt S X V x l i * V x i * X + errorAt S X V x l i * V x i * X) := by
  simp only [residue,errorAt,Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc,
    (letter_orth S x l i).sq]
  abel

/-- Collect the unsymmetrized terms in the first variation (sec:reuse). -/
lemma cross_id :
    agg S (residue S X V)*X = X*(1-capOp S V)*X - (crossOp S X V + crossOp S X V) := by
  have h : agg S (fun x l i => letter S x l i * (X*X)) = X*X := by
    rw [← agg_r,agg_letter,Matrix.one_mul]
  rw [agg_r,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,capOp,agg_l,agg_r]
  simp only [agg] at h
  simp only [agg,cross_one,sum_add_distrib,sum_sub_distrib,m_sub,m_add,h,crossOp]

#print axioms cap_le
#print axioms cross_id
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
