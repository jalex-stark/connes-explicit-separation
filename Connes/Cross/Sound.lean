import Connes.Cross.Apply
import Connes.Arch.Read
import Connes.ClipSound
import Connes.Pack.Perfect
import Connes.Sync.Main

/-! Score bound for a ternary game extended by recoverable questions. -/
namespace MIPStar.Connes.Cross

open Matrix AltPort Square Clip Crown
noncomputable section
variable {w l l' n m t r b j : ℕ}
  {s : Scheme l w} {s' : Scheme l' w} {f : Fin w → Probe l}
  {f' : Fin w → Probe (l+l')} {u : Guide (l+l') w n m}
  {p : Wire.Plan n w} {c : Board n m} {C : ℝ}

def budget (t : ℕ) := 2^t - 1

/-- A certificate provides the extra rows on the same state. -/
def Completes (s : Scheme l w) (s' : Scheme l' w) (t : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {Q : Clip.Bits w k} {δ : ℝ} (g : Registers T Q δ),
    Verified g s → ∀ i, Made g (budget t) (s' i)

def width (t : ℕ) := 27+t

theorem price_width (δ : ℝ) (t : ℕ) :
    512*price δ (budget t) = 2^(width t)*δ := by
  have h : 1 ≤ (2:ℕ)^t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : (budget t:ℝ)+1 = 2^t := by exact_mod_cast Nat.sub_add_cancel h
  rw [price,e,width,pow_add _ 27,show (2:ℝ)^27 = 134217728 by norm_num]
  ring

end
end MIPStar.Connes.Cross
