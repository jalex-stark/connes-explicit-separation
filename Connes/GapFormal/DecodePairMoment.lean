import Connes.GapFormal.DecodeMajor

/-! costrank.tex, eq:rank. Keep two coordinates of between-line variance. -/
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

variable [Nontrivial A]


/-- Control the squared changes of the leading gap and remainder by twice the distance (eq:rank). -/
lemma keep_two (u v : Rank A → ℝ) :
    (spread u-spread v)^2+(rest u-rest v)^2 ≤ 2*dist u v := by
  have k := pair_le (fun i => (u i - v i)^2) (fun _ => sq_nonneg _) (before A).ne
  unfold spread rest dist
  linarith only [k]

variable (p : Draw B) (v : B → Rank A → ℝ)

/-- Taking the first gap commutes with averaging (eq:rank). -/
lemma spread_mean : spread (meanV p v) = p.E fun i => spread (v i) := by
  simp only [spread,p.sub,meanV]

/-- Taking the remaining mass commutes with averaging (eq:rank). -/
lemma rest_mean : rest (meanV p v) = p.E fun i => rest (v i) := by
  simp only [rest,p.sub,p.const,meanV]

/-- Keep the variances of both rank statistics in the second moment inequality (eq:rank). -/
theorem moment_pair : 2*p.E (fun i => mass (v i)) ≥
    2*mass (meanV p v)+(p.E (fun i => (spread (v i))^2)-(spread (meanV p v))^2) +
    (p.E (fun i => (rest (v i))^2)-(rest (meanV p v))^2) := by
  have k := p.mono fun i => keep_two (v i) (meanV p v)
  rw [p.add,p.scale,avg_dist,spread_mean,rest_mean,
    dist_moment p (fun i => spread (v i)),dist_moment p (fun i => rest (v i))] at k
  rw [spread_mean,rest_mean]
  linarith only [k]

#print axioms moment_pair
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
