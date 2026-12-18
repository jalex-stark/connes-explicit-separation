module

public import Connes.Wide.Terminal
public import Connes.UnitBill.Launch

@[expose] public section
/-! Quantitative inputs with a shared additive marker.
The order comparison uses w = 2⁻¹⁰ and multiplier 2²⁶. -/
namespace MIPStar.Connes.CommonCut
open Wide (lam)

noncomputable def w : ℝ := (1/2)^10
theorem w_pos : 0 < w := by norm_num [w]

structure Schedule (γ β ν η ρ : ℝ) : Prop where
  pos : 0 < η
  rad : 0 < γ
  small : γ ≤ 1/128
  terminal : 1024^2*(8^2*(6*η)) ≤ (γ/4096)^2
  terminal_error : β ≤ (1/2)^32*(γ/8)
  defect : ρ ≤ (1/2)^32*(γ/8)
  variance : (2*1024^2 * ((8*γ) * (20/lam γ * (3*η))) + 2*β^2) + 2*((1024+1)*β) ≤
    (8*γ)*ν
  direct : 2*ν+2^26*ρ ≤ w*γ

namespace Schedule
variable {γ β ν η ρ : ℝ} (p : Schedule γ β ν η ρ)
include p

theorem level : 0 < 2*γ := mul_pos (by norm_num) p.rad
theorem lam_pos : 0 < lam γ := mul_pos p.rad (by norm_num)
theorem leakage : (2*γ)⁻¹ * lam γ * (1/16)⁻¹ ≤ (1/2)^10 := by
  have h := p.rad
  unfold lam
  field_simp
  norm_num

end Schedule
end MIPStar.Connes.CommonCut
