module

public import Connes.Weighted.Precision
public import Connes.Weighted.Phase

@[expose] public section
/-! Initial estimates for the variable target. The two exponents at
selection account for normalization and both integrated costs. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown FiveSharp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d k m : ℕ} [NeZero d] {B : Base d} {D : CMatrix d} {θ : ℝ}

theorem Basic.seed (h : Basic B D (2048*(12*θ))) (hθ : 0 ≤ θ)
    (hle : θ ≤ tiny (m+242)) (hD : IsSelfAdjoint D) (ha : hsNorm D = 1) :
    ∃ P, Stage B (2^22) P P (384*12) (m/2+100) (m+142+12) (m/2+65+12) ∧
      0 < hsNorm P ∧ disp B.z P ≤ budget (m/2+100) (hsNorm P) := by
  let U : Option (Fin 9) → UnitaryMatrix d := fun j => j.elim B.z B.G
  have hu : ∀ i, disp (U i) D ≤ 7*(2048*(12*θ)) := by
    rintro (_ | i)
    · exact h.z.trans (by linarith only [h.pos])
    · exact h.moveG i
  have hm : (Fintype.card (Option (Fin 9)):ℝ)*(2*(7*(2048*(12*θ)))) ≤
      tiny ((m/2+100)*2+2) := by
    apply le_trans _ (tiny_mul (m:=22) (n:=m+242) (by omega))
    apply le_trans _ (mul_le_mul_of_nonneg_left hle (by positivity))
    simp only [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    linarith only [hθ]
  have hn : charge B (2^22) 4608 (D^2) ≤ tiny ((m+142+12)*2+2) := by
    apply (h.charge_sharp hD).trans
    have hl := pow_le_pow_left₀ hθ hle 2
    rw [tiny_pow] at hl
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (tiny_mul (by omega))
  obtain ⟨P,hp,hpos,hv,hq⟩ := pick (m:=m/2+100) (n:=m+142+12)
    (show IsHermitian D from hD) ha U hu (charge B (2^22) 4608)
    (fun X => charge_nonneg _ _ _) hm hn
  rw [show (384:ℕ)*12 = 4608 by decide]
  refine ⟨P,⟨hp,?_,paid_of_charge hp.nonneg hq,?_⟩,hpos,hv none⟩
  · exact (cost_sup _ _ (fun i => hv (some i))).trans
      (half_le_self (budget_nonneg _ hpos.le))
  · rw [sub_self,hsNorm_zero]
    exact budget_nonneg _ hpos.le

theorem seed_of_weight (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k)
    (hθ : 0 ≤ θ) (hle : θ ≤ tiny (m+242)) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Cut.residual u i * T) ≤ θ) :
    ∃ P, Stage (first u) (2^22) P P (384*12) (m/2+100) (m+142+12) (m/2+65+12) ∧
      0 < hsNorm P ∧ disp (first u).z P ≤ budget (m/2+100) (hsNorm P) := by
  have hx (i : Fin 27) : disp (u i) (weight T) ≤ 2*θ :=
    (weight_move _ _ _).trans (mul_le_mul_of_nonneg_left (h i) (by norm_num))
  have hz (i : Fin 41) : WeightedNear (weight T) θ (Crown.read u (words i))
      (target (-1) i) :=
    (weight_test _ (Cut.residual u i)).le.trans (hw i)
  have hdec : Decoded u (weight T) (12*θ) :=
    ⟨fun i => (hx i).trans (by linarith only [hθ]),read_rows (weight_self T) hx hz⟩
  exact hdec.basic.seed hθ hle (weight_self T) (weight_unit T hT)

#print axioms seed_of_weight
end MIPStar.Connes.Weighted
