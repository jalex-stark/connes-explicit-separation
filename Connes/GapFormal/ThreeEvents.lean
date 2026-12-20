import Connes.GapFormal.CenteredEvent

/-! Dinur/paper/costreuse.tex, centering on three events.
The same proof permits counting both failures on a simultaneous failure.
It needs only a lower bound on their sum with the two-success mismatch. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Finset Matrix
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {ι T : Type} [Fintype ι] [Fintype T]

/-- Event at a local center with a pointwise bound on displacement (sec:reuse). -/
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

/-- Mean event mass at the common vector (sec:reuse). -/
def common := p.E fun z => N₂ (a.E z *ᵥ ξ)
/-- Mean event mass at the selected local centers (sec:reuse). -/
def localMass := p.E fun z => N₂ (a.E z *ᵥ a.C z)
/-- Mean displacement from the midpoint including its spread allowance (sec:reuse). -/
def variation := p.E fun z => N₂ (ξ-a.m z)+a.w z
/-- Signed inner product correction from the midpoint shift (sec:reuse). -/
def correction := p.E fun z => ip ξ (ξ-a.m z)

/-- Transfer event mass to a common vector while retaining the signed correction (sec:reuse). -/
lemma pay (h : EventPrice b γ π c α) (hb : 0 < b) :
    (b+γ)*a.common p ξ ≤ b*(a.localMass p/α)+γ^2*π*N₂ ξ+
      b^2*(π*a.variation p ξ)+2*b*γ*(π*a.correction p ξ) := by
  have e := p.mono fun z => h.point (ξ:=ξ) hb (a.proj z) (a.pos z) (a.move z)
  simpa only [common,localMass,variation,correction,div_eq_mul_inv,p.add,p.scale,
    p.scale',p.const] using e

variable {δ φ β : ℝ}

/-- The three local prices cover the common squared norm together with its full variation.
Neither independence nor a uniform input law is needed (sec:reuse). -/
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

#print axioms Focus.pay
#print axioms Focus.three
end MIPStar.GapFormal.ScalePrice
