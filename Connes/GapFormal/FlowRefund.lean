import Connes.GapFormal.FlowStop

/-! costblock.tex eq:common. At one point the term due to any
right action depends on the mean effect alone. -/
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


/-- Reduction in squared discrepancy due to a common right action (eq:common). -/
def refund (X M U : Op ι) := 2*tr (X*M*X*U) - sqF (X*U)

omit [Nonempty F] in
/-- Expand one squared discrepancy using the physical projector (eq:common). -/
lemma loss_one (b : Xᴴ = X) (x : Point F) (l : Line F) (i : F) :
    sqF (errorAt S X V x l i) =
      tr (letter S x l i*(X*X)) - refund X (letter S x l i) (V x i) := by
  have q := letter_orth S x l i
  have e : sqF (letter S x l i * X) = tr (letter S x l i*(X*X)) := by
    rw [sqF,dot,conjTranspose_mul,b,q.star,← Matrix.mul_assoc,
      Matrix.mul_assoc X (letter S x l i) (letter S x l i),q.sq,Matrix.mul_assoc,
        rotate X,Matrix.mul_assoc]
  rw [errorAt,diff,e,dot,conjTranspose_mul,b,q.star,refund]
  simp only [Matrix.mul_assoc]
  ring

omit [Nonempty F] in
/-- The average reduction depends only on the mean point effect (eq:common). -/
lemma refund_mean (x : Point F) (i : F) :
    (S.lines x).E (fun l => refund X (letter S x l i) (V x i)) =
    refund X ((S.M x).E i) (V x i) := by
  simp only [refund,Draw.sub,Draw.scale,Draw.const,← mixed_trace,m_right,m_left]
  rfl

/-- Write the effort as the input mass minus the total reduction (eq:common). -/
lemma effort_eq (b : Xᴴ = X) : 2*effort S X V = tr (X*X) -
    (Pts).E (fun x => ∑ i, refund X ((S.M x).E i) (V x i)) := by
  have e : sumE S (fun x l i => tr (letter S x l i*(X*X))) = tr (X*X) := by
    rw [← tr_agg,← agg_r,agg_letter,Matrix.one_mul]
  rw [effort,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),← e]
  simp only [sumE,loss_one S X V b,sum_sub_distrib,Draw.sub,Draw.sum,refund_mean]

omit [Nonempty F] in
/-- The primary mean measurement is a feasible common action (eq:common). -/
lemma primary_valid : Valid (primary S) :=
  ⟨mean_pos S,fun x => (S.M x).sum_eq_one.le⟩

#print axioms effort_eq
#print axioms primary_valid
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
