import Connes.GapFormal.MenuResult
import Connes.GapFormal.CrossError

/-! Dinur/paper/costreuse.tex sec:reuse. Three disjoint events use
different auxiliary centers. Keep the linear correction term until the
three addresses are averaged with their exact mixing proportions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Finset Matrix
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {ι : Type} [Fintype ι] {π b c γ α w : ℝ}

/-- Control the cross term by a weighted sum of squares (sec:reuse). -/
private lemma weighted_cauchy (x y : ι → ℂ) (z : ℝ)
    (hc : 0 ≤ c) (hw : 0 ≤ w) (hm : N₂ y ≤ c*w) :
    2*z*ip x y ≤ c*N₂ x + z^2*w := by
  rcases hc.eq_or_lt with rfl|hc
  · rw [zero_mul] at hm
    have hy := cauchy x y
    have hz := le_trans hy (mul_nonpos_of_nonneg_of_nonpos (sq_nonnegative _) hm)
    rw [sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)),mul_zero,zero_mul,zero_add]
    exact mul_nonneg (sq_nonneg _) hw
  · apply le_of_mul_le_mul_left _ hc
    have h := sq_nonnegative (c • x - z • y)
    rw [sq_sub,sq_scale,sq_scale,ip_smul_l,ip_smul_r] at h
    linarith only [h,mul_le_mul_of_nonneg_left hm (sq_nonneg z)]

/-- Choice of Young coefficient for one event, allowing downward rounding (sec:reuse). -/
structure EventPrice (b γ π c α : ℝ) : Prop where
  share : 0 < π
  move : 0 ≤ c
  price : 0 < α
  rate : 1+c-γ*π ≤ b*π*(1-α)

variable {E : Op ι} {ξ m C : ι → ℂ}

/-- Project the common vector and charge the projected displaced vector, the local variation, and
a signed correction at the local midpoint (sec:reuse). -/
theorem EventPrice.point (h : EventPrice b γ π c α) (hb : 0 < b)
    (e : Orth E) (hw : 0 ≤ w) (hm : N₂ (m-C) ≤ c*w) :
    (b+γ)*N₂ (E *ᵥ ξ) ≤ b*(N₂ (E *ᵥ C)/α)+γ^2*π*N₂ ξ+
      b^2*(π*(N₂ (ξ-m)+w))+2*b*γ*(π*ip ξ (ξ-m)) := by
  let v := E *ᵥ ξ
  have hv : ip v ξ = N₂ v := (ip_sym _ _).trans (e.energy ξ).symm
  have hj : ip v (E *ᵥ C) = ip v C := e.reduce v C (e.applied ξ)
  have h₁ : 2*ip v C ≤ α*N₂ v + N₂ (E *ᵥ C)/α := by
    apply le_of_mul_le_mul_left _ h.price
    rw [mul_add,mul_div_cancel₀ _ h.price.ne']
    have q := Moving.ip_young (E *ᵥ C) v α
    rw [ip_sym _ v,hj] at q
    linarith only [q]
  have h₂ := weighted_cauchy v (m-C) (b*π) h.move hw hm
  have h₃ := Moving.ip_young (v-(γ*π) • ξ) (ξ-m) (b*π)
  rw [ip_sub_l,ip_smul_l,sq_sub,sq_scale,ip_smul_r,hv] at h₃
  rw [ip_sub_r,hv] at h₃
  rw [ip_sub_r] at h₂
  apply le_of_mul_le_mul_left _ h.share
  change π*((b+γ)*N₂ v) ≤ _
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ (mul_pos hb h.share).le,
    mul_le_mul_of_nonneg_right h.rate (sq_nonnegative v)]

#print axioms EventPrice.point
end MIPStar.GapFormal.ScalePrice
