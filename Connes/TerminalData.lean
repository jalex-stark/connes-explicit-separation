module

public import Connes.TerminalLink
public import Connes.ThermalPotential

@[expose] public section
/-! TERMINAL §9. Energy and trace budgets required of a stacked column. -/
namespace MIPStar.Connes.Terminal

open ThomGame.Analysis Crown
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

structure Plan.Valid (r : Plan) : Prop where
  profile : r.p.Valid
  window : r.w.Valid
  link : Link r.p r.w r.b r.o
  factor : 256 ≤ r.p.factor
  gamma : 0 < r.γ
  ep : 0 ≤ r.e
  length : r.Y ≤ (r.e/2)^2
  charge : r.γ⁻¹ * r.β ≤ r.f
  buffer : 2*(256*r.e+r.f) ≤ r.w.buffer
  output : 2*(r.e+r.f) ≤ r.o
  distnonneg : 0 ≤ 256*r.e+r.f
  outnonneg : 0 ≤ r.e+r.f
  cap : r.Y ≤ tiny 252
  loss : 21*r.γ ≤ r.p.lost
  half : 1/2 ≤ 1-21*r.γ
  cut : tiny 104 ≤ r.p.cut^2

def initial : Plan :=
  ⟨thermal,basicWindow,tiny 40,tiny 252,tiny 243,tiny 122,tiny 164,tiny 124,tiny 124⟩

set_option exponentiation.threshold 1024

theorem initial_valid : initial.Valid := by
  constructor
  · exact thermal_valid
  · exact basic_valid
  · exact thermal_link
  all_goals norm_num [initial,thermal,basicWindow,tiny]

#print axioms initial_valid

end
end MIPStar.Connes.Terminal
