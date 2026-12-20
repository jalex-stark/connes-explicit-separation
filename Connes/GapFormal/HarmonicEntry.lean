import Connes.GapFormal.HarmonicDet

/-! costweighted.tex eq:deduct. Spectral entry estimate including both singular axes. -/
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


variable {x y : ℝ} (L R U : Op ι)
omit [DecidableEq ι] in
/-- Bound one spectral contribution including both zero eigenvalue cases (eq:deduct). -/
lemma entry (p : 0 ≤ x) (q : 0 ≤ y) (m : x = 0 → L = 0) (n : y = 0 → R = 0)
    (k : R-L = (x-y) • U) :
    gap x y * sqF U ≤ rateK*sqF (R-L) + rateG*(x⁻¹*y*sqF L+x*y⁻¹*sqF R) +
      rateJ*(sqF (R-L)-sqF R-sqF L) := by
  have f : sqF (R-L) = (x-y)^2*sqF U := by rw [k,Block.sq_scale]
  rcases p.eq_or_lt with a|a
  · have s := m a.symm
    have t : gap x y = (x-y)^2 := by simp [gap,kernel,← a]
    rw [t,← f]
    simp only [s,sub_zero,← a,_root_.inv_zero,zero_mul,add_zero,sub_self,rateK]
    rw [show sqF (0 : Op ι) = 0 by simp [sqF,dot,tr]]
    linarith only [sqF_nn R]
  rcases q.eq_or_lt with b|b
  · have s := n b.symm
    have t : gap x y = (x-y)^2 := by simp [gap,kernel,← b]
    rw [t,← f]
    simp only [s,zero_sub,Block.neg_sq,← b,_root_.inv_zero,mul_zero,zero_mul,add_zero,rateK]
    rw [show sqF (0 : Op ι) = 0 by simp [sqF,dot,tr]]
    linarith only [sqF_nn L]
  obtain ⟨t,w⟩ := ratio_eq a b
  have c := two_form (rate_trace w) (rate_det w t) (sqF_nn L) (sqF_nn R) (HS.cs R L
    |>.trans_eq (mul_comm _ _))
  rw [rate_gap a b,mul_assoc,← f,diff]
  linarith only [c]

#print axioms entry
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
