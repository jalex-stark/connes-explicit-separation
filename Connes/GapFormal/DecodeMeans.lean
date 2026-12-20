import Connes.GapFormal.DecodePad

/-! costrank.tex. Normalization, means and vector variance. -/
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


variable (p : Draw A) (u : A → B → ℝ)

/-- Pointwise mean of a finite array of vectors (sec:directions). -/
def meanV (j : B) := p.E fun i => u i j

/-- Each probability weight is at most one (sec:directions). -/
lemma weight_max (i : A) : p.w i ≤ 1 :=
  (single_le_sum (f:=p.w) (fun j _ => p.pos j) (mem_univ i)).trans p.total.le

/-- The collision mass of a probability distribution is at most one (sec:directions). -/
lemma mass_cap : mass p.w ≤ 1 := by
  refine le_trans (sum_le_sum ?_) p.total.le
  intro i _
  rw [pow_two]
  exact mul_le_of_le_one_right (p.pos i) (weight_max p i)

/-- Average the first vector inside the inner product (sec:directions). -/
lemma avg_inner (g : B → ℝ) :
    p.E (fun i => inner (u i) g) = inner (meanV p u) g := by
  simp only [meanV,inner,p.sum,p.scale']

/-- Average the second vector inside the inner product (sec:directions). -/
lemma inner_avg (g : B → ℝ) :
    p.E (fun i => inner g (u i)) = inner g (meanV p u) := by
  simp only [meanV,inner,p.sum,p.scale]

/-- Compute mean squared distance from the componentwise mean (sec:directions). -/
lemma avg_dist :
    p.E (fun i => dist (u i) (meanV p u)) = p.E (fun i => mass (u i))-mass (meanV p u) := by
  simp only [dist,mass,meanV,p.sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => dist_moment p (fun i => u i j)

omit [Fintype A] in
/-- Squared distance is nonnegative (sec:directions). -/
lemma dist_pos (f g : B → ℝ) : 0 ≤ dist f g := sum_nonneg fun _ _ => sq_nonneg _

/-- Squared mass of a mean is at most the mean squared mass (sec:directions). -/
lemma avg_mass : mass (meanV p u) ≤ p.E fun i => mass (u i) := by
  rw [← sub_nonneg,← avg_dist]
  exact p.nn fun i => dist_pos _ _

#print axioms avg_mass
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
