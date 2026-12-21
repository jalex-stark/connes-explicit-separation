import Connes.Phase3Wing.Sector
import Deprecated.Connes.Phase3Wing.Port
import Deprecated.Connes.EnergyBlocks

/-! Declarations formerly in `Connes.Phase3Wing.Sector` that no main theorem uses. -/

/-! Square and sum the four directional estimates using the ordered
right-hand cuts. No commutation assumption on those cuts is needed. -/
namespace MIPStar.Connes.Phase3Wing.Balance
open Square AltPort Matrix Trit Clip Cross
noncomputable section
variable {d k w n : ℕ} {δ α : ℝ} {T : Rect d k}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {F : Scene g} {p : Pin w} {i j : J}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

theorem collect (e : i ≠ j) (a : Tick F p i 0 n) (b : Tick F p i 1 n)
    (c : Tick F p i 2 n) (d : Tick F p i 3 n) :
    Slide T (2*(price δ n+9216*δ)) (g.u (F.addr j,0)) (g.u p) true := by
  have h : ∀ x, F.Direction p x (adj x i) (price δ n) := by
    intro x
    fin_cases x
    · exact a
    · exact b
    · exact c
    · exact d
  apply combine F
  intro x
  apply (F.orientation x j (g.u p)).mp
  rw [AtVec,L_mul,L_neg,L_mul]
  have k := h x j
  rw [Scene.turn _ _ e] at k
  exact k.of_negative.trans ((Square.Close.L (F.eigen x j) (g.u p)).neg.symm)

end
end MIPStar.Connes.Phase3Wing.Balance
