import Connes.GapFormal.TiledCost
import Connes.GapFormal.PackedPrice

/-! Dinur/paper/costpacked.tex eq:packedprice, applied to the actual
pair of measurements. All three fields of the comparison are retained. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Real ScalePrice
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι) (X : Op ι)

variable [DecidableEq κ] (D : Z × H → Projectors (A × B) κ)
  {R : Z → A → Op ι} {T : P → Op ι}

/-- Collect the final two square-root terms in the packed estimate (eq:packedprice). -/
private lemma finish_cost {y a m b η : ℝ}
    (h : y ≤ √W.rootError*a+√(W.rootError+2*√(W.collision*W.rootError))*b)
    (h₁ : a ≤ m+√(2*η)+√(W.collision*W.rootError)*b)
    (h₂ : b ≤ W.off*√η) :
    y ≤ √W.rootError*m+W.packed*√η := by
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h₁
  refine h.trans (le_trans (b:=√W.rootError*
    (m+√2*√η+√(W.collision*W.rootError)*(W.off*√η))+
    √(W.rootError+2*√(W.collision*W.rootError))*(W.off*√η)) ?_ ?_)
  · refine add_le_add (mul_le_mul_of_nonneg_left (h₁.trans ?_) (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg _))
    exact add_le_add_right (mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg _)) _
  · unfold W.packed
    exact le_of_eq (by ring)

/-- Eq:coherentcost with the packed price. The vector on the prefix side is fixed before the
challenge and the hash. The full measurement may vary with both (eq:packedprice). -/
theorem OneHit.packed (Y : Matrix κ ι ℂ) (hf : Collision μ f W.rootError)
    (hg : Collision ν g W.collision) (hr : ∀ z a, Orth (R z a))
    {U : Z × H → A × B → Op ι} (hu : ∀ z a, Orth (U z a))
    (he : ∀ z i, U z (jointLabel f g z i) = T i) (ht : ∀ i, Orth (T i))
    (e : OneHit μ f R T W.rootError) :
    √((μ.product ν).E (corrected C D f g R Y)) ≤
    √W.rootError*√(prior Y D (μ.product ν) U)+
    W.packed*√(lost C Y D (μ.product ν) (jointLabel f g)) := by
  have hd : 0 ≤ W.rootError := by norm_num [W.rootError]
  have hc : 0 ≤ W.collision := by norm_num [W.collision]
  have h := e.split_cost C D Y hf hg hd hc hr ht
  have h₁ := (hf.product hg hc).return_mean C Y D (mul_nonneg hc hd) hu he
  rw [sqrt_mul (mul_nonneg hc hd)] at h₁
  have h₂ := hf.drop_cost C D Y hg (by norm_num [W.rootError]) hc
    (by norm_num [W.collision])
  exact finish_cost h h₁ h₂

#print axioms OneHit.packed
end MIPStar.GapFormal.HS
