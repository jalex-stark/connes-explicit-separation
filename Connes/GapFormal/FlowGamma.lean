import Connes.GapFormal.FlowStationary

/-! costflow.tex eq:Euler and costreuse.tex. Directional variance
survives the subtraction of any common right action. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 340000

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


/-- Average the discrepancy times its adjoint over all letters (eq:Euler). -/
def gamma := agg S fun x l i => errorAt S X V x l i * (errorAt S X V x l i)ᴴ

/-- The discrepancy operator is positive (eq:Euler). -/
lemma gamma_pos : 0 ≤ gamma S X V := agg_pos S fun _ _ _ => gram_star_nn _

/-- Its trace is twice the mean effort (eq:Euler). -/
lemma gamma_trace : tr (gamma S X V) = 2*effort S X V := by
  rw [gamma,tr_agg,effort,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply congrArg (sumE S)
  funext x l i
  exact rotate _ _

omit [DecidableEq ι] in
/-- Subtracting any common action costs at least the centered variance (eq:Euler). -/
lemma centered (p : Draw A) (U : A → Op ι) (Y : Op ι) (h : ∀ i, (U i)ᴴ = U i) :
    mix p.w (fun i => U i * (X*Xᴴ) * U i) -
      mix p.w U * (X*Xᴴ) * mix p.w U ≤
      mix p.w (fun i => (U i*X-Y)*(U i*X-Y)ᴴ) := by
  have e := gram_star_nn (mix p.w U*X-Y)
  simp only [conjTranspose_sub,conjTranspose_mul,h,m_herm p U h,Matrix.sub_mul,
    Matrix.mul_sub,m_sub,m_left,m_right,m_const] at e ⊢
  simp only [Matrix.mul_assoc] at e ⊢
  rw [← sub_nonneg]
  convert e using 1
  abel

/-- The discrepancy operator covers the directional variance of the input (eq:Euler). -/
theorem gamma_lower : D S (X*Xᴴ) - L S (X*Xᴴ) ≤ gamma S X V := by
  rw [D,L,← m_sub,gamma,agg]
  apply m_mono
  intro x
  simp only [pinch,m_sum,← sum_sub_distrib]
  exact sum_le_sum fun i _ => centered X (S.lines x) (fun l => letter S x l i)
    (X * V x i) fun l => (letter_orth S x l i).star

#print axioms gamma_trace
#print axioms gamma_lower
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
