import Connes.GapFormal.RawDecompose

/-! costenergy.tex eq:varD. Variance estimate without choosing conditional padded lines. -/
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

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real Decoder
omit [DecidableEq ι]
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Slots
variable (s : Slots e L T)

variable (Y : Point F → Line F → ι → ℂ)
local notation "U" => (localAvg (e:=e) Y)
local notation "Y₁" => (s.row Y)
local notation "U₁" => (s.sampled (localAvg (e:=e) Y))

/-- Solve the centered covariance inequality for the root variance (eq:varD). -/
lemma combine {X J V W Z Y : ℝ} (p : 0 ≤ X) (q : J ≤ X) (r : V ≤ Y)
    (a : Z ≤ rep*X) (b : X ≤ √J*√W + √Z*√V) :
    √X ≤ √W + √(rep*Y) := by
  rcases p.eq_or_lt with g|g
  · rw [← g,sqrt_zero]
    positivity
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr g)
  rw [mul_self_sqrt p,mul_add]
  refine b.trans (add_le_add (mul_le_mul_of_nonneg_right (sqrt_le_sqrt q) (sqrt_nonneg _)) ?_)
  rw [sqrt_mul (by norm_num [rep] : 0 ≤ rep),← mul_assoc, mul_comm (√X),← sqrt_mul
    (by norm_num [rep] : 0 ≤ rep)]
  exact mul_le_mul (sqrt_le_sqrt a) (sqrt_le_sqrt r) (sqrt_nonneg _) (sqrt_nonneg _)

/-- Bound point variation directly from the incidence law of the padded prompts (eq:varD). -/
lemma variance :
    √(var (Pts) U) ≤ √((Lns).E (fun w => var (Par) (Y₁ w))) +
      √(rep*(var (Pts) U + (Pts).E (fun x => var (e.lines x) (Y x)))) := by
  have a := add_le_add (cov_avg U₁ Y₁) (cov_bound (Lns) (s.along U) (s.perLine Y))
  rw [cov_identity] at a
  refine combine (var_nn _ _) ?_ ?_ (s.along_bound U) a
  · exact (le_add_of_nonneg_right (var_nn _ _)).trans_eq (s.slot_sum U)
  · exact (le_add_of_nonneg_left ((Lns).nn fun _ => var_nn _ _)).trans_eq (s.row_sum Y)

open Block

/-- Mean within-line variance of sampled matrices (eq:varD). -/
def lineVar (Z : Point F → Line F → Op ι) :=
  (Lns).E fun w => varM (Par) (fun i => Z (s.atPt w i) (s.prompt w i))

/-- Apply the covariance estimate to a matrix-valued array (eq:varD). -/
lemma matrix (Z : Point F → Line F → Op ι) :
    √(varM (Pts) (fun x => mix (e.lines x).w (Z x))) ≤ √(s.lineVar Z) +
      √(rep*(varM (Pts) (fun x => mix (e.lines x).w (Z x)) +
        (Pts).E fun x => varM (e.lines x) (Z x))) := by
  simp only [lineVar,var_flat,flat_mix]
  exact s.variance (fun x w => HS.flat (Z x w))

#print axioms variance
#print axioms matrix
end Slots
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
