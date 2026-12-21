import Connes.Cross.Registers
import Deprecated.Connes.Cross.Calc

/-! Declarations formerly in `Connes.Cross.Registers` that no main theorem uses. -/

/-! Signed primary and secondary comparisons on the rectangular vector. -/
namespace MIPStar.Connes.Cross

open Matrix AltPort Square Trit Clip
noncomputable section
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {p : Obs d} {s : Scheme l w} {X : Fin l → Obs d}

theorem exists_registers (n : 0 ≤ δ) (h : Raw T Q X s δ) {f : Fin w → Probe l}
    (e : supplied s f = true) : Nonempty (Registers T Q δ) := by
  have z : ∀ i, Copy T (yes (Q i)) δ := fun i => supplies n h e (i,0)
  unfold Copy at z
  choose A g a using z
  exact ⟨n,A,g,a⟩

namespace Registers

variable (g : Registers T Q δ)

variable {a b c : Pin w}

end Registers
end
end MIPStar.Connes.Cross
