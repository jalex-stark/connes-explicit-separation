module

public import Connes.Accel.Bound
public import Connes.Weighted.Weight
public import Connes.Weighted.Phase

@[expose] public section
/-! Initial estimates for the variable target. The two exponents at
selection account for normalization and both integrated costs. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted FiveSharp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d k m : ℕ} [NeZero d] {B : Base d} {D : CMatrix d} {θ : ℝ}

theorem seed {ε : ℝ} (h : Basic B D ε)
    (hle : ε ≤ tiny (m+90)) (hD : IsSelfAdjoint D) (ha : hsNorm D = 1)
    (hn : charge B (2^21) 5120 (D^2) ≤ tiny ((m+69+10)*2+2)) :
    ∃ P, Stage B (2^21) P P (512*10) (m/2+40) (m+69+10) (m/2+12+10) ∧
      0 < hsNorm P ∧ disp B.z P ≤ budget (m/2+40) (hsNorm P) := by
  let U : Option (Fin 9) → UnitaryMatrix d := fun j => j.elim B.z B.G
  have hu : ∀ i, disp (U i) D ≤ 7*ε := by
    rintro (_ | i)
    · exact h.z.trans (by linarith only [h.pos])
    · exact h.moveG i
  have hm : (Fintype.card (Option (Fin 9)):ℝ)*(2*(7*ε)) ≤
      tiny ((m/2+40)*2+2) := by
    apply le_trans _ (tiny_mul (m:=8) (n:=m+90) (by omega))
    apply le_trans _ (mul_le_mul_of_nonneg_left hle (by positivity))
    simp only [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    linarith only [h.pos]
  obtain ⟨P,hp,hpos,hv,hq⟩ := pick (m:=m/2+40) (n:=m+69+10)
    (show IsHermitian D from hD) ha U hu (charge B (2^21) 5120)
    (fun X => charge_nonneg _ _ _) hm hn
  rw [show (512:ℕ)*10 = 5120 by decide]
  refine ⟨P,⟨hp,?_,paid_of_charge hp.nonneg hq,?_⟩,hpos,hv none⟩
  · exact (cost_sup _ _ (fun i => hv (some i))).trans
      (half_le_self (budget_nonneg _ hpos.le))
  · rw [sub_self,hsNorm_zero]
    exact budget_nonneg _ hpos.le

theorem seed_of_weight (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k)
    (hθ : 0 ≤ θ) (hle : θ ≤ tiny (m+159)) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Cut.residual u i * T) ≤ θ) :
    ∃ P, Stage (first u) (2^21) P P (512*10) (m/2+40) (m+69+10) (m/2+12+10) ∧
      0 < hsNorm P ∧ disp (first u).z P ≤ budget (m/2+40) (hsNorm P) := by
  have hx (i : Fin 27) : disp (u i) (weight T) ≤ 2*θ :=
    (weight_move _ _ _).trans (mul_le_mul_of_nonneg_left (h i) (by norm_num))
  have hz (i : Fin 41) : WeightedNear (weight T) θ (Crown.read u (words i))
      (target (-1) i) :=
    (weight_test _ (Cut.residual u i)).le.trans (hw i)
  have hdec : Decoded u (weight T) (12*θ) :=
    ⟨fun i => (hx i).trans (by linarith only [hθ]),read_rows (weight_self T) hx hz⟩
  apply seed hdec.basic _ (weight_self T) (weight_unit T hT)
  · apply (charge_bound hdec.basic (weight_self T)).trans
    have hl := pow_le_pow_left₀ hθ hle 2
    rw [tiny_pow] at hl
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (tiny_mul (by omega))
  · apply le_trans _ (tiny_mul (m:=15) (n:=m+159) (by omega))
    linarith only [hθ,hle]

#print axioms seed_of_weight
end MIPStar.Connes.Accel
