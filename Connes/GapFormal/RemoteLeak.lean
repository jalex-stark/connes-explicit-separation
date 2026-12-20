import Connes.GapFormal.LeakCharge

/-! Dinur/paper/costreuse.tex and costshort.tex, eq:merged. The batch report disappears from the
leakage when its orthogonal blocks are summed. -/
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

variable [DecidableEq ι] (P : Projectors A ι) (M : POVM B ι) (u : ι → ℂ)

variable (Q : Projectors F ι)

/-- A commuting remote operator also commutes with the pinched effect (eq:merged). -/
lemma pinch_commutes {D : Op ι} (R : Op ι) (h : ∀ a, Commute D (P.E a))
    (g : Commute D R) : Commute D (HS.pinch P R) := by
  unfold Commute SemiconjBy HS.pinch
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun a _ => (((h a).mul_right g).mul_right (h a)).eq

omit [DecidableEq ι] in
/-- Commuting operators can be exchanged on a vector (eq:merged). -/
lemma commute_apply {D E : Op ι} (h : Commute D E) :
    D *ᵥ E *ᵥ u = E *ᵥ D *ᵥ u := by rw [mulVec_mulVec,mulVec_mulVec,h.eq]

/-- Summing remote report blocks restores the original leakage (eq:merged). -/
theorem erase (h : ∀ b a, Commute (Q.E b) (P.E a)) (g : ∀ b c, Commute (Q.E b) (M.E c)) :
    ∑ b, leak P M (Q.E b *ᵥ u) = leak P M u := by
  have e (b : F) (c : B) := commute_apply u
    (pinch_commutes P (M.E c) (h b) (g b c)).symm
  simp only [leak,e,sum_sub_distrib,resolve]
  rw [sum_comm]
  simp only [resolve]

/-- Orthogonal report vectors have additive squared energy (eq:merged). -/
lemma direct (v : F → ι → ℂ) (h : ∀ d, Q.E d *ᵥ v d = v d) :
    ∑ d, N₂ (v d) = N₂ (∑ d, v d) := by
  have e (d) : Q.E d *ᵥ ∑ b, v b = v d := by
    rw [mulVec_sum,sum_eq_single d]
    · exact h d
    · intro b _ hb
      calc
        _ = Q.E d *ᵥ Q.E b *ᵥ v b := congrArg (Q.E d *ᵥ ·) (h b).symm
        _ = _ := by rw [mulVec_mulVec,BridgePath.proj_orthogonal Q d b (Ne.symm hb),zero_mulVec]
    · simp
  exact (sum_congr rfl fun d _ => congrArg BridgeJoin.sq (e d).symm).trans (resolve Q _)

#print axioms erase
#print axioms direct
end Leakage
end MIPStar.GapFormal.ScalePrice
