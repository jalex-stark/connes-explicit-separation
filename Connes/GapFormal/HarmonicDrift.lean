import Connes.GapFormal.HarmonicJoint

/-! costweighted.tex. Half the average deduction is the D minus L drift. -/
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

open Real
variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)


include h in
/-- Compute the average offset using the difference between sampled and mean actions
(sec:weighted). -/
lemma relief_eq : relief p T H = 2*(p.E (fun j => ∑ i, tr (H*(T j).E i*H*(T j).E i)) -
    ∑ i, tr (H*(M₀).E i*H*(M₀).E i)) := by
  have g (i : F) := two_draws p (fun j => sandwich h ((T j).E i))
  have w (U V : Op ι) : sandwich h U - sandwich h V = sandwich h (U-V) := by
    simp only [sandwich,Matrix.mul_sub,Matrix.sub_mul]
  have v (i : F) :
      mix p.w (fun j => sandwich h ((T j).E i)) = sandwich h ((M₀).E i) := by
    simp only [sandwich,m_left,m_right,Leakage.avg]
  simp only [relief,Draw.sum,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have s (l j : A) : ((T l).E i - (T j).E i)ᴴ = (T l).E i - (T j).E i := by
    rw [conjTranspose_sub,(orth _ _).star,(orth _ _).star]
  simpa only [varM,v i,sand_sq h ((M₀).posSemidef i).isHermitian.eq,w,sand_sq h (s _ _),
    sand_sq h (orth _ _).star,offset] using g i

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

include h in
/-- The mean offset is twice the directional correction in the effort bound (sec:weighted). -/
theorem relief_sum : (Pts).E (fun x => relief (S.lines x) (S.P x) H) = 2*drift S H := by
  rw [drift,Matrix.mul_sub,tr_sub,L_pair]
  simp only [relief_eq h,Channel.D,pinch,Matrix.mul_sum,tr_sum,← m_left,mixed_trace,
    Draw.scale,Draw.sub,Scan.M,Matrix.mul_assoc]

#print axioms relief_sum
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
