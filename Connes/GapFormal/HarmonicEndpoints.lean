import Connes.GapFormal.HarmonicSide

/-! costblock.tex. Integration of end energies. -/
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


variable (k : ∀ j, Rule Q h (T j))
include k

/-- The average lost mass is twice the integrated discarded block cost (sec:flow). -/
lemma border_eq : 2*Q.avg (border Q h p T) = avglost p T H := by
  unfold border
  simp only [Grid.draw,Grid.sum,symmetric,frontCost]
  congr 1
  refine p.cong fun j => p.cong fun l => sum_congr rfl fun i _ => ?_
  exact norm_moment _ Q ((k l).piece i) _

/-- Control the integrated missed cost by half the lost mass (sec:flow). -/
theorem side_cap : 2*Q.avg (side Q h p T) ≤ avglost p T H := by
  rw [← border_eq Q h p T k]
  exact mul_le_mul_of_nonneg_left (Grid.mono _ (side_le Q h p T)) (by norm_num)

/-- Control integrated local mismatch by the lost mass (sec:flow). -/
theorem gap_cap' : Q.avg (gapCost Q h p T) ≤ avglost p T H := by
  rw [← border_eq Q h p T k,← Grid.mul]
  exact Grid.mono _ (gap_le Q h p T)

#print axioms side_cap
#print axioms gap_cap'
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
