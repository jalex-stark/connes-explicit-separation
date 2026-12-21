import Connes.Dinur.BridgePath.Family
import Deprecated.Connes.Dinur.BridgePath.Binary
import Deprecated.Connes.Dinur.Inspection

/-! Declarations formerly in `Connes.Dinur.BridgePath.Family` that no main theorem uses. -/

/-! Binary mask families for the two 31-bit schedules and the fixed-width
construction. Each family gives a concrete finite law for the path bound. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge
open scoped MatrixOrder

variable {m K d : ℕ}

namespace Family

variable [NeZero K] (W : Family m K d) {A B ι κ : Type}

def tests (C : BinaryGrid m K A B) : Tests (Labels K) A B :=
  W.charts.geometry.tests C

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {S : Board (Labels K) A B ι κ} {C : BinaryGrid m K A B}
  {x : ι × κ → ℂ} {y : Labels K → ι × κ → ℂ} {P a e₂ e₃ m₂ m₃ : ℝ}

/-- No label-geometry or spectral premises remain. The comparison events
are the concrete whole-character tests. A caller can also use a finer
table by applying Geometry.normalized_paths with the corresponding Agrees. -/
theorem bound (hp : 0 < P) (hq : P ≤ 1) (hx : BridgeJoin.sq x = P) (hd : 0 < d)
    (cost : Costs S x y (W.tests C) (a * Real.sqrt (1-P))
      (e₂ * Real.sqrt (1-P)) (e₃ * Real.sqrt (1-P))
      (m₂ * Real.sqrt (1-P)) (m₃ * Real.sqrt (1-P))) :
    BridgeJoin.sq (normalizeVec x) = 1 ∧
      S.cubeMean C (dot m) (normalizeVec x) unif ≤
        chordPrice a e₂ e₃ m₂ m₃ ^ 2 * ((1-P) / (P * (1-bias K d))) ∧
      S.swap.cubeMean C.swap (dot m) (normalizeVec x) unif ≤
        chordPrice a e₂ e₃ m₂ m₃ ^ 2 * ((1-P) / (P * (1-bias K d))) := by
  simpa only [Source.beta, Fintype.card_fin, bias] using
    W.charts.geometry.normalized_paths hp hq hx hd W.good (W.charts.geometry.passes C) cost

end Family

end MIPStar.Connes.Dinur.BridgePath
