import Connes.GapFormal.BlockMean
import Connes.GapFormal.BlockTotals

/-! costblock.tex and costramp.tex. The independent-prompt full
discrepancy equals twice the primary variance. -/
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

namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

open Bill
variable {Q : Grid}

variable {H : Op ι} (h : 0 ≤ H) (p : Draw A) (T : A → Projectors F ι)

/-- Mean change cost over independent prompts (sec:flow). -/
def avgfull (H : Op ι) := p.E fun i => p.E fun j => full H (T i) (T j)

/-- Expand the mean change by subtracting the squared means (sec:flow). -/
lemma avgfull_eq (H : Op ι) : avgfull p T H =
    2*(sqF H - ∑ a, sqF (H*(Leakage.avg p T).E a)) := by
  have e (a : F) : p.E (fun i => p.E (fun j => delta H ((T i).E a) ((T j).E a))) =
      2*varM p (fun i => H*(T i).E a) := by
    simp only [delta,Matrix.mul_sub,two_draws]
  simp_rw [avgfull,full,Draw.sum,e,varM,m_left]
  rw [← Finset.mul_sum,sum_sub_distrib,← p.sum]
  simp only [resolve_r,Draw.const,Leakage.avg]

/-- Write the squared product norm as a trace of the two squares (sec:flow). -/
lemma square_mean (g : Hᴴ = H) {U : Op ι} (u : Uᴴ = U) :
    sqF (H*U) = tr (U^2*H^2) := by
  rw [sqF,dot,conjTranspose_mul,g,u,← Matrix.mul_assoc,rotate _ U,pow_two,pow_two]
  simp only [Matrix.mul_assoc]

include h in
/-- Identify average change with twice the primary variance trace (sec:flow). -/
lemma avgfull_var : avgfull p T H =
    2*tr ((1-∑ a, (Leakage.avg p T).E a ^ 2)*H^2) := by
  rw [avgfull_eq,Matrix.sub_mul,Matrix.one_mul,tr_sub,Matrix.sum_mul,tr_sum]
  have k : sqF H = tr (H^2) := by rw [sqF,dot,h.posSemidef.isHermitian.eq,pow_two]
  have g (a : F) := ((Leakage.avg p T).posSemidef a).isHermitian.eq
  simp_rw [k,square_mean h.posSemidef.isHermitian.eq (g _)]

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

include h in
/-- Average the independent prompt identity over points (sec:flow). -/
lemma delta_average :
    (Pts).E (fun x => avgfull (S.lines x) (S.P x) H) = 2*tr (C₁*H^2) := by
  simp only [avgfull_var h,Channel.variance,Matrix.sub_mul,tr_sub,← m_right,
    mixed_trace,Draw.scale,Draw.sub,Draw.const,primary,Scan.M]

#print axioms delta_average
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
