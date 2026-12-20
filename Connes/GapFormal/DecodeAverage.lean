import Connes.GapFormal.DecodeRanges

/-! costrank.tex. Integrate the signed bound across lines. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill


variable (p : Draw A) (b l w s e : A → ℝ)

/-- Evaluate the expression on the means and second moments of the line variables
(sec:directions). -/
def signedMean := main (p.E b) (p.E l) (p.E w) (p.E fun i => (b i)^2)
  (p.E fun i => (l i)^2)

/-- Average the two pointwise bounds and preserve the strict margin (sec:directions). -/
theorem average_signed (bp : ∀ i, 0 ≤ b i) (lp : ∀ i, 0 ≤ l i) (ep : ∀ i, 0 ≤ e i)
    (lp' : ∀ i, l i ≤ 1-b i) (sp : ∀ i, s i ≤ 1)
    (k : ∀ i, w i ≤ b i*s i+e i) (g : ∀ i, w i ≤ s i+l i)
    (he : p.E e ≤ 103/10000) (hs : p.E s ≤ limit) : signedMean p b l w < 9/1000 := by
  have bp' := p.nn bp
  have lm := p.mono lp'
  rw [p.sub,p.const] at lm
  have j := sub_nonneg.mp (variance_pos p l)
  unfold signedMean
  rcases le_total (p.E b) (914/1000) with r|r
  · have a := supported bp' r
    have i := p.mono (fun x => a.line (lp x) (ep x) (cost_pos bp') (sp x) (k x) (g x))
    simp only [show ∀ x : ℝ, diff*x^2/4 = diff/4*x^2 by intro x; ring,
      sub_sq,p.add,p.sub,p.scale,p.scale',p.const] at i
    apply signed lm (p.nn lp) j
    linarith only [i,mul_le_mul_of_nonneg_left hs a.tp,mul_le_mul_of_nonneg_left he a.gp]
  · have f := p.mono g
    rw [p.add] at f
    exact direct r lm (f.trans (add_le_add_left hs _)) (sub_nonneg.mp (variance_pos p b)) j

#print axioms average_signed
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
