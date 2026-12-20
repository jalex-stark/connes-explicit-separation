import Connes.GapFormal.BatchFloor

/-! Dinur/paper/costweighted.tex eq:jointM with the replacements of
costreuse.tex. Keep the operator square after averaging all questions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

/-- Applying an operator average gives the average of the images (eq:jointM). -/
lemma apply_mix (p : Draw A) (T : A → Op ι) (u : ι → ℂ) :
    mix p.w T *ᵥ u = p.mean (fun i => T i *ᵥ u) := by
  simp only [mix,sum_mulVec,smul_mulVec,Draw.mean]

namespace Scan
open Curve
variable [DecidableEq ι] [Field F] (S : Scan F ι) (u : ι → ℂ)
  (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Report failure effect at a fixed batch question (eq:jointM). -/
def missAt (t : Batch F) := S.loss (member b.slots t) (b.hash t.2.2) (Q t)

/-- I−B_h for a hidden slot and a full batch response (eq:jointM). -/
def miss := mix (bunch F b.law).w (S.missAt b Q)

/-- Upper bound the mean bill while retaining the square of the mean failure (eq:jointM). -/
lemma ceiling (g : ∀ t, S.free (Q t)) :
    S.due u b ≤ numerator * ip u (S.miss b Q *ᵥ u) - 4*N₂ (S.miss b Q *ᵥ u) := by
  let p := bunch F b.law
  have h : S.due u b ≤ p.E (fun t => numerator * ip u (S.missAt b Q t *ᵥ u)
      - 4*N₂ (S.missAt b Q t *ᵥ u)) :=
    p.mono fun t => S.debt_bound u _ _ _ (g t)
  rw [p.sub,p.scale,p.scale] at h
  refine h.trans ?_
  rw [miss,apply_mix,Draw.mean_ip]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (p.jensen _) (by norm_num))

/-- Costreuse numerator, 12-slot factor, prism domination and three collision factors. Valid on
every input, including unnormalized ones (eq:jointM). -/
theorem joint (g : ∀ t, S.free (Q t)) (m : Masks F) (h : m.Fits b) :
    denominator*S.amount u ≤ numerator*ip u (S.miss b Q *ᵥ u) - 4*N₂ (S.miss b Q *ᵥ u) :=
  (S.floor u b m h).trans (S.ceiling u b Q g)

#print axioms ceiling
#print axioms joint
end Scan
end Leakage
end MIPStar.GapFormal.ScalePrice
