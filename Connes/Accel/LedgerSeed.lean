module

public import Connes.Accel.Schedule
public import Connes.Accel.Sharp
public import Connes.Weighted.Weight
public import Connes.Weighted.Phase

@[expose] public section
/-! Initial estimates for the variable target. The two exponents at
selection account for normalization and both integrated costs. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted FiveSharp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d k m : ℕ} [NeZero d] {B : Base d} {D : CMatrix d} {θ : ℝ}

theorem ledger_seed {ε : ℝ} (h : Basic B D ε)
    (hle : ε ≤ tiny (m+90)) (hD : IsSelfAdjoint D) (ha : hsNorm D = 1)
    (hn : invoice B (2^21) 5120 (D^2) ≤ tiny ((m+59+10)*2+2)) :
    ∃ P, Schedule B (2^21) P P (512*10) (m/2+40) (m+59+10) (m/2+12+10) ∧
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
  obtain ⟨P,hp,hpos,hv,hq⟩ := pick (m:=m/2+40) (n:=m+59+10)
    (show IsHermitian D from hD) ha U hu (invoice B (2^21) 5120)
    (fun X => invoice_pos _ _ _) hm hn
  rw [show (512:ℕ)*10 = 5120 by decide]
  refine ⟨P,⟨hp,?_,ledger_of_invoice hp.nonneg hq,?_⟩,hpos,hv none⟩
  · exact (cost_sup _ _ (fun i => hv (some i))).trans
      (half_le_self (budget_nonneg _ hpos.le))
  · rw [sub_self,hsNorm_zero]
    exact budget_nonneg _ hpos.le

#print axioms ledger_seed

theorem project_schedule {n g : ℕ} {P Q : CMatrix d}
    (h : Schedule B n P Q 0 (m+9) (m+59) (m/2+12))
    (hp : 0 < hsNorm P) (hz : disp B.z P ≤ budget (m/2+40) (hsNorm P))
    (hg : g ≤ m/2) (hu : g ≤ m) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (tiny m) (tiny g) := by
  have ha := hp.le
  have hb := hsNorm_nonneg Q
  have hs : 6*hsNorm P ≤ 8*hsNorm Q := by
    have ht := hs_triangle Q P
    rw [hsNorm_sub_comm Q P] at ht
    have he := h.near.trans (budget_le (n:=2) ha (by omega))
    rw [budget, show tiny 2 = 1/4 by norm_num [tiny]] at he
    linarith only [ht,he]
  have hd : hsNorm P ≤ 2*hsNorm Q := by linarith only [hs,hb]
  apply Weighted.project (B:=B) h.proj (by linarith only [hp,hd]) hu
  · intro i
    apply (disp_le_sqrt B.G Q i (k:=6) (by norm_num) (by norm_num)).trans
    exact (mul_le_mul_of_nonneg_left h.energy (by norm_num : (0:ℝ) ≤ 6)).trans
      (six_budget hb hs _)
  · apply (move_lipschitz B.z P Q).trans
    have he := (mul_le_mul_of_nonneg_left h.near (by norm_num : (0:ℝ) ≤ 2)).trans
      (budget_scale (k:=m/2+11) (m:=1) ha (by norm_num) (by omega))
    exact ((add_le_add hz he).trans (budget_sum (k:=g+7) ha (by omega) (by omega))).trans
      (change_scale hb hd (by omega))
  · intro j
    have ht := h.mass.at_start (budget_nonneg _ ha) h.proj.nonneg
      (sub_nonneg.mp h.proj.one_sub_nonneg)
    exact WeightedNear.mono (ht (.inr (.inr j)))
      ((budget_scale (k:=m+56) (m:=3) ha (by norm_num) (by omega)).trans
        (change_scale hb hd (by omega)))

#print axioms project_schedule
end MIPStar.Connes.Accel
