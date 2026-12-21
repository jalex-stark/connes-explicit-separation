import Connes.Phase3Small.DriftCuts

namespace MIPStar.Connes.Phase3Small.Drift
open Square Matrix Finset Weft AltPort Mux
noncomputable section
variable {l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l t} {o : Play l t} {T : Rect d k} {δ : ℝ}
    (D : Coast.Rates (w:=w) r (s.board o) T δ)
    (h : s.Valid w o) (paid : Coast.Paid (w:=w) r s o 600000)
    (chk : Checked (w:=w) r s o)

theorem zero (A : Meter I d) (f : I → I) (v : I) (q : ∀ a, (f a).val < 2)
    (hv : ¬ v.val < 2) : (A.post f).P v = 0 := by
  change A.bunch f v = _
  simp only [Meter.bunch,show ∀ i, f i ≠ v from fun i e => hv (e ▸ q i),if_false,sum_const_zero]

include h paid chk

end
end MIPStar.Connes.Phase3Small.Drift
