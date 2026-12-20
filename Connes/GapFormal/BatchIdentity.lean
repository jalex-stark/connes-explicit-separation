import Connes.GapFormal.BatchView

/-! Dinur/paper/costweighted.tex. The batch view represents exactly
the normalized agreement (B_h − χ I)/(1−χ) on the averaged field data. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

namespace BatchView
open Curve
variable [Field F] [DecidableEq ι] (m : Masks F) (b : Codes.Bundle F)
  (Q : Batch F → Projectors Digest ι) (h : m.Fits b) (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Agreement at a specified point using the sampled key and slot (sec:weighted). -/
def hitScore (x : Point F) (a : Sample F) :=
  score S x (key b a) (report Q a)

/-- Recover batch failure from agreement at the sampled point (sec:weighted). -/
lemma actual :
    S.miss b Q = 1 - mix (draw b).w (fun a => hitScore b Q S (point b a) a) := by
  rw [Scan.miss,draw,m_product,← m_const (bunch F b.law) (1 : Op ι),← m_sub]
  exact m_cong _ fun t => loss_as_score S (member b.slots t) (b.hash t.2.2) (Q t)

omit [Field F] in
/-- Centering the hashed outcome subtracts the same constant from agreement (sec:weighted). -/
lemma adjust (D : POVM F ι) (k : FunctionSet F) (V : Projectors Seven ι) :
    ∑ a, D.E a * centered V (k a) =
    (∑ a, D.E a * V.E (k a)) - chi • (1 : Op ι) := by
  simp only [centered,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,sum_sub_distrib,
    ← Finset.smul_sum,D.sum_eq_one]

/-- Average the centered agreement conditional on the point (sec:weighted). -/
lemma compare (z : Point F) :
    ∑ a, (S.M z).E a * view m b Q h z a =
    (1-chi)⁻¹ • (mix (posterior m b h z).w (hitScore b Q S z) - chi • (1 : Op ι)) := by
  simp only [view,Rj,Matrix.mul_smul,← Finset.smul_sum,← m_left,← m_sum,
    adjust,m_sub,m_const]
  rfl

/-- Compute the batch agreement operator from the true batch failure effect (sec:weighted). -/
theorem normalized :
    valueOp S (view m b Q h) = 1 - (1-chi)⁻¹ • S.miss b Q := by
  have e := m_cond (draw b) (point b) (key b) m.random (conditionalLaw m b h)
    (hitScore b Q S)
  simp only [valueOp,compare,m_scale,m_sub,m_const,actual,posterior,e]
  have g (X : Op ι) :
      (1-chi)⁻¹ • (X - chi • (1 : Op ι)) = 1 - (1-chi)⁻¹ • ((1 : Op ι)-X) := by
    rw [smul_sub,smul_sub,smul_smul]
    norm_num [chi]
    module
  exact g _

#print axioms actual
#print axioms normalized
end BatchView
end Channel
end MIPStar.GapFormal.ScalePrice
