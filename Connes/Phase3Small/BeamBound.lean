import Connes.Phase3Small.BeamOld

namespace MIPStar.Connes.Phase3Small.Beam
open Tide (Reading positive amp enough scale)
open Square Crown Weft
open Double (Readout Roles Test Plan)
open Mask (played Strong)
open Mux (Meter)
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

def Restores (z : w.p.Centers) (q : Double.Test) (c : Board n m) (a : ℝ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {δ : ℝ}, Rates (w:=w) z q T δ → size T = 1 →
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (a*δ))

variable [NeZero N] [NeZero M]

end
end MIPStar.Connes.Phase3Small.Beam
