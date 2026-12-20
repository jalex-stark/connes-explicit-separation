import Connes.GapFormal.BlockJoint

/-! costenergy.tex eq:varD. Resolve a fixed prompt into its full
report blocks. The event that two reports coincide retains a block. -/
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

namespace Prompt
open Block
variable {W : Type} [Fintype W] [DecidableEq B] (P : Projectors A ι)
  (p : Draw W) (f : W → A → B) (H : Op ι)

/-- Coarse pinching keeps the block on agreement of the readings and sets it to zero otherwise
(eq:varD). -/
lemma retain (g : A → B) (i j : A) :
    P.E i * pinch (HS.coarse P g) H * P.E j =
      if g i = g j then P.E i * H * P.E j else 0 := by
  rw [Matrix.mul_assoc]
  have k := pinch_right (HS.coarse P g) H (g j)
  have r : (HS.coarse P g).E (g j)*P.E j = P.E j := by rw [coarse_fine,if_pos rfl]
  have l : pinch (HS.coarse P g) H * P.E j = (HS.coarse P g).E (g j) * H * P.E j := by
    simpa only [Matrix.mul_assoc,r] using congrArg (fun X => X*P.E j) k
  rw [l,← Matrix.mul_assoc,← Matrix.mul_assoc,fine_coarse]
  split <;> simp

/-- Probability of retaining a given report block (eq:varD). -/
def retainRate (i j : A) : ℝ := p.E fun w => if f w i = f w j then 1 else 0

/-- Input matrix pinched after a specified coarse reading (eq:varD). -/
def fixed (w : W) := pinch (HS.coarse P (f w)) H

omit [Fintype A] [Fintype B] in
/-- Each retention probability lies between zero and one (eq:varD). -/
lemma probability (i j : A) : 0 ≤ retainRate p f i j ∧ retainRate p f i j ≤ 1 := by
  constructor
  · exact p.nn fun w => by split <;> norm_num
  · exact (p.mono (g:=fun _ => 1) fun w => by split <;> norm_num).trans_eq (p.const _)

/-- The mean pinching scales each report block by its retention probability (eq:varD). -/
lemma mean (i j : A) :
    P.E i * mix p.w (fixed P f H) * P.E j =
      retainRate p f i j • (P.E i*H*P.E j) := by
  simp_rw [← m_left,← m_right,fixed,retain,retainRate,← m_point]
  apply m_cong
  intro w
  split <;> simp

/-- Compute the mean squared norm of one retained block (eq:varD). -/
lemma single (i j : A) : p.E (fun w => sqF (P.E i*fixed P f H w*P.E j)) =
    retainRate p f i j * sqF (P.E i*H*P.E j) := by
  rw [retainRate,← p.scale']
  apply p.cong
  intro w
  rw [fixed,retain]
  split <;> simp [sqF,dot,tr]

#print axioms mean
#print axioms single
end Prompt
end Grove
end MIPStar.GapFormal.ScalePrice
