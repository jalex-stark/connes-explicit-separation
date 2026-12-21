import Connes.Weighted.Channels
import Connes.Weighted.Source

/-! Explicit cost of the part of a trajectory ending at any of the
local tests. The full length is at most 4 · 4096 blocks. -/
namespace MIPStar.Connes.Weighted

open Crown AltPort FiveSharp

variable {d n k : ℕ} {D X : CMatrix d} {r ε : ℝ} {B : Base d}

/-- All slots in the complete family of trajectories. -/
abbrev Place (n k : ℕ) := Fin (k+1) × Track n × Slot

noncomputable def checkPrice (B : Base d) (w : Place n k) : CMatrix d →ₗ[ℝ] ℝ :=
  let t := tests B w.2.2
  (price t.1 t.2).comp ((track B w.2.1 * (block B n ^ w.1.val)).restrictScalars ℝ)

end MIPStar.Connes.Weighted
