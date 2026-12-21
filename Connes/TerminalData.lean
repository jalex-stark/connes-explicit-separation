import Connes.TerminalLink
import Connes.ThermalPotential

/-! TERMINAL §9. Energy and trace budgets required of a stacked column. -/
namespace MIPStar.Connes.Terminal

open AltPort Crown
noncomputable section

structure Plan where
  p : Profile
  w : Window
  γ : ℝ
  Y : ℝ
  b : ℝ
  o : ℝ
  β : ℝ
  e : ℝ
  f : ℝ

set_option exponentiation.threshold 1024

end
end MIPStar.Connes.Terminal
