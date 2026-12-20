import Connes.GapFormal.FlowDensity

/-! costflow.tex and costblock.tex, eq:common. Expectation of the sum over scalar labels. All
algebra is in the physical projectors. -/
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

/-- Data indexed by point, private line and scalar letter (eq:common). -/
abbrev Table (F R : Type) := Point F → Line F → F → R

/-- Average an operator sum over the sampled point and line (eq:common). -/
def agg (Z : Table F (Op ι)) :=
  mix (Pts).w fun x => mix (S.lines x).w fun l => ∑ i, Z x l i

/-- Average a real sum over the sampled point and line (eq:common). -/
def sumE (f : Table F ℝ) :=
  (Pts).E fun x => (S.lines x).E fun l => ∑ i, f x l i

/-- Physical projector at a point, line and letter (eq:common). -/
def letter (x : Point F) (l : Line F) (i : F) := (S.P x l).E i

variable (Z Y : Table F (Op ι)) (f g : Table F ℝ)

/-- Operator averaging preserves sums of tables (eq:common). -/
lemma agg_add : agg S (Z+Y) = agg S Z + agg S Y := by
  simp only [agg,Pi.add_apply,sum_add_distrib,m_add]

/-- Operator averaging preserves differences of tables (eq:common). -/
lemma agg_sub : agg S (Z-Y) = agg S Z - agg S Y := by
  simp only [agg,Pi.sub_apply,sum_sub_distrib,m_sub]

/-- Operator averaging commutes with real scaling (eq:common). -/
lemma agg_scale (r : ℝ) : agg S (r • Z) = r • agg S Z := by
  simp only [agg,Pi.smul_apply,← Finset.smul_sum,m_scale]

/-- Take the adjoint inside the average of operator sums (eq:common). -/
lemma agg_star : (agg S Z)ᴴ = agg S (fun x l i => (Z x l i)ᴴ) := by
  simp only [agg,mix,conjTranspose_sum,conjTranspose_smul,star_trivial]

/-- Averaging positive entries gives a positive operator (eq:common). -/
lemma agg_pos {Z : Table F (Op ι)} (h : ∀ x l i, 0 ≤ Z x l i) : 0 ≤ agg S Z :=
  mix_nn (Pts).pos _ fun x => mix_nn (S.lines x).pos _ fun l => sum_nonneg fun i _ => h x l i

/-- Move left multiplication through the operator average (eq:common). -/
lemma agg_l (X : Op ι) :
    X * agg S Z = agg S (fun x l i => X * Z x l i) := by
  simp only [agg,← m_left,Matrix.mul_sum]

/-- Move right multiplication through the operator average (eq:common). -/
lemma agg_r (X : Op ι) :
    agg S Z * X = agg S (fun x l i => Z x l i * X) := by
  simp only [agg,← m_right,Matrix.sum_mul]

/-- Take the trace term by term in the operator average (eq:common). -/
lemma tr_agg : tr (agg S Z) = sumE S fun x l i => tr (Z x l i) := by
  simp only [agg,sumE,mixed_trace,tr_sum]

/-- The averaged sum of nonnegative numbers is nonnegative (eq:common). -/
lemma sum_pos {f : Table F ℝ} (h : ∀ x l i, 0 ≤ f x l i) : 0 ≤ sumE S f :=
  Draw.nn _ fun x => Draw.nn _ fun l => sum_nonneg fun i _ => h x l i

/-- Pointwise comparison bounds the averaged scalar sum (eq:common). -/
lemma sum_mono {f g : Table F ℝ} (h : ∀ x l i, f x l i ≤ g x l i) :
    sumE S f ≤ sumE S g :=
  Draw.mono _ fun x => Draw.mono _ fun l => sum_le_sum fun i _ => h x l i

/-- Averaging all physical letter projectors gives the identity (eq:common). -/
lemma agg_letter : agg S (letter S) = 1 := by simp only [agg,letter,Projectors.sum,m_const]

omit [Nonempty F] in
/-- Each physical letter is an orthogonal projection (eq:common). -/
lemma letter_orth (x : Point F) (l : Line F) (i : F) : Orth (letter S x l i) :=
  orth (S.P x l) i

#print axioms tr_agg
#print axioms agg_letter
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
