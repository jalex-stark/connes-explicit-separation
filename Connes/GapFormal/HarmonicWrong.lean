import Connes.GapFormal.HarmonicMean

/-! costblock.tex. Orthogonal mismatch projection for two independent directions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

variable (P R : Projectors F ι)


open Real
variable (U V : Op ι)

/-- Root mismatch changes by at most the Frobenius distance (sec:flow). -/
lemma wrong_move :
    √(HS.wrong P R V) ≤ √(HS.wrong P R U) + √(sqF (U-V)) := by
  rw [← aligned_loss,← aligned_loss]
  have e := pay_diff (V-HS.aligned P R V) (U-HS.aligned P R U)
  have w : HS.aligned P R (U-V) = HS.aligned P R U-HS.aligned P R V := by
    simp only [HS.aligned,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib]
  rw [show U-HS.aligned P R U-(V-HS.aligned P R V) =
    U-V-HS.aligned P R (U-V) by rw [w]; abel,aligned_loss P R (U-V)] at e
  refine (sqrt_le_iff.mpr ⟨by positivity,e⟩).trans ?_
  exact add_le_add le_rfl (sqrt_le_sqrt (sub_le_self _ (sum_nonneg fun i _ => sqF_nn _)))

/-- The mismatch of a mean is at most the mean mismatch (sec:flow). -/
lemma wrong_mix (p : Draw A) (T : A → Op ι) :
    HS.wrong P R (mix p.w T) ≤ p.E (fun j => HS.wrong P R (T j)) := by
  simp only [← aligned_loss]
  have w : HS.aligned P R (mix p.w T) = mix p.w (fun i => HS.aligned P R (T i)) := by
    simp only [HS.aligned,← m_left,← m_right,m_sum]
  rw [w,← m_sub]
  exact sub_nonneg.mp (mpos p (fun i => T i-HS.aligned P R (T i)))

/-- Write mismatch as the total squared norm less agreement (sec:flow). -/
lemma wrong_trace (s : Uᴴ = U) :
    HS.wrong P R U = sqF U - ∑ i, tr (U*P.E i*U*R.E i) := by
  simp only [HS.wrong,← read_product P R U]
  simp only [dot,conjTranspose_mul,s,BridgePath.proj_star,
    Matrix.mul_assoc]

#print axioms wrong_move
#print axioms wrong_mix
#print axioms wrong_trace
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
