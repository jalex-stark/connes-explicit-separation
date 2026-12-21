import Connes.GapFormal.MenuResult
import Connes.GapFormal.ApplyMotion

/-! Dinur/paper/costreuse.tex sec:reuse. Three disjoint events use
different auxiliary centers. Keep the linear correction term until the
three addresses are averaged with their exact mixing proportions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Finset Matrix
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

section
variable {ι : Type} [Fintype ι] {π b c γ α w : ℝ}

/-- Control the cross term by a weighted sum of squares. -/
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

/-- Choice of Young coefficient for one event, allowing downward rounding. -/
structure EventPrice (b γ π c α : ℝ) : Prop where
  share : 0 < π
  move : 0 ≤ c
  price : 0 < α
  rate : 1+c-γ*π ≤ b*π*(1-α)

variable {E : Op ι} {ξ m C : ι → ℂ}

/-- Project the common vector and charge the projected displaced vector, the local variation, and
a signed correction at the local midpoint. -/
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

end

/-! Dinur/paper/costreuse.tex, centering on three events.
The same proof permits counting both failures on a simultaneous failure.
It needs only a lower bound on their sum with the two-success mismatch (sec:reuse). -/
variable {ι T : Type} [Fintype ι] [Fintype T]

/-- Event at a local center with a pointwise bound on displacement. -/
structure Focus (T ι : Type) [Fintype ι] (c : ℝ) where
  E : T → Op ι
  m : T → ι → ℂ
  C : T → ι → ℂ
  w : T → ℝ
  proj : ∀ z, Orth (E z)
  pos : ∀ z, 0 ≤ w z
  move : ∀ z, N₂ (m z-C z) ≤ c*w z

namespace Focus
variable {b γ π c α : ℝ} (a : Focus T ι c) (p : Draw T) (ξ : ι → ℂ)

/-- Mean event mass at the common vector. -/
def common := p.E fun z => N₂ (a.E z *ᵥ ξ)
/-- Mean event mass at the selected local centers. -/
def localMass := p.E fun z => N₂ (a.E z *ᵥ a.C z)
/-- Mean displacement from the midpoint including its spread allowance. -/
def variation := p.E fun z => N₂ (ξ-a.m z)+a.w z
/-- Signed inner product correction from the midpoint shift. -/
def correction := p.E fun z => ip ξ (ξ-a.m z)

/-- Transfer event mass to a common vector while retaining the signed correction. -/
lemma pay (h : EventPrice b γ π c α) (hb : 0 < b) :
    (b+γ)*a.common p ξ ≤ b*(a.localMass p/α)+γ^2*π*N₂ ξ+
      b^2*(π*a.variation p ξ)+2*b*γ*(π*a.correction p ξ) := by
  have e := p.mono fun z => h.point (ξ:=ξ) hb (a.proj z) (a.pos z) (a.move z)
  simpa only [common,localMass,variation,correction,div_eq_mul_inv,p.add,p.scale,
    p.scale',p.const] using e

variable {δ φ β : ℝ}

/-- The three local prices cover the common squared norm together with its full variation.
Neither independence nor a uniform input law is needed. -/
theorem three (d : Focus T ι c) (f : Focus T ι 0) (hb : 0 < b) (hg : 0 ≤ γ)
    (hp : EventPrice b γ π c α) (hf : EventPrice b γ φ 0 β)
    (ht : 2*π+φ = 1)
    (hm : π*a.correction p ξ+π*d.correction p ξ+φ*f.correction p ξ = 0)
    (hw : π*a.variation p ξ+π*d.variation p ξ+φ*f.variation p ξ = δ)
    (hd : γ*N₂ ξ ≤ a.common p ξ + d.common p ξ + f.common p ξ) :
    γ*(N₂ ξ+δ) ≤ (a.localMass p+d.localMass p)/α+f.localMass p/β+(b+γ)*δ := by
  apply le_of_mul_le_mul_left _ hb
  rw [add_div]
  linarith only [a.pay p ξ hp hb,d.pay p ξ hp hb,f.pay p ξ hf hb,
    congrArg (fun z : ℝ => 2*b*γ*z) hm,congrArg (fun z : ℝ => b^2*z) hw,
    congrArg (fun z : ℝ => γ^2*N₂ ξ*z) ht,
    mul_le_mul_of_nonneg_left hd (add_nonneg hb.le hg)]

end Focus

end MIPStar.GapFormal.ScalePrice
