module

public import Connes.CrownHeat

@[expose] public section
/-! FINITE2 §2. A quantitative replacement for uniqueness of the nearest
invariant vector. This is where one-sided compression is used on test matrices. -/

namespace MIPStar.Connes.Crown

open ThomGame.Analysis Finset

noncomputable section
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {x : UnitaryMatrix d}
  {s δ : ℝ}

private theorem dot_edit [NeZero d] {X Y Z : CMatrix d} {r : ℝ}
    (a : hsNorm X ≤ 1) (b : hsNorm (Y-Z) ≤ r) :
    (metric d).dot X Y - (metric d).dot X Z ≤ r := by
  rw [← (metric d).sub']
  exact (dot_cs _ _).trans ((mul_le_mul a b (hsNorm_nonneg _) zero_le_one).trans_eq (one_mul _))

private theorem diff_sq (x : UnitaryMatrix d) (X : CMatrix d) :
    disp x X ^ 2 = 2*((metric d).dot X X - (metric d).dot X (act x⁻¹ X)) := by
  rw [← disp_inv, disp, ← metric_self, (metric d).sub, (metric d).sub', (metric d).sub',
    act_dot, (metric d).flip (act x⁻¹ X)]
  ring

/-- Three Hilbert–Schmidt distances bound the squared displacement.
There is no dimension term and no projection assumption on the heat map. -/
theorem near_fixed [NeZero d] [NeZero h] {X : CMatrix d}
    (hx : hsNorm X ≤ 1) {a b c : ℝ} (u : disp x X ≤ a)
    (p : hsNorm (heat U n X - heat U n (heat U n X)) ≤ b)
    (q : hsNorm (act x⁻¹ (heat U n X) - heat U n (act x⁻¹ (heat U n X))) ≤ c) :
    disp x (heat U n X) ^ 2 ≤ 2*(a+b+c) := by
  let P := heat U n X
  let Q := act x⁻¹ P
  have mp : hsNorm P ≤ 1 := (matrixLazyMarkov_pow_hsNorm_le U n X).trans hx
  have bp : hsNorm (heat U n P - P) ≤ b := by rw [hsNorm_sub_comm]; exact p
  have bu : hsNorm (X-act x X) ≤ a := by rw [hsNorm_sub_comm]; exact u
  have l := dot_edit hx bp
  have m := dot_edit mp bu
  have r := dot_edit hx (show hsNorm (Q-heat U n Q) ≤ c from q)
  rw [(metric d).flip P X, (metric d).flip P (act x X), act_adj] at m
  rw [diff_sq]
  change 2*((metric d).dot (heat U n X) P - (metric d).dot (heat U n X) Q) ≤ _
  rw [heat_adj, heat_adj]
  linarith only [l,m,r]

namespace Base

variable {B : Base d} {X : CMatrix d}

theorem Small.power_cost (t : B.Small X s) :
    Real.sqrt (cost B.powers X) ≤ 6*s := by
  have m := B.powers_le X
  have u := sum_le_sum (s := univ)
    (fun i _ => pow_le_pow_left₀ (disp_pos _ _) (t i) 2)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at u
  apply Real.sqrt_le_iff.mpr
  exact ⟨mul_nonneg (by norm_num) t.pos, by linarith only [m,u,sq_nonneg s]⟩

theorem Small.edit (u : Good B.powers n s) (w : B.Small X (512*s))
    (hx : matrixOpNorm X ≤ 1) : hsNorm (X-heat B.powers n X) ≤ 2^18*s := by
  linarith only [(u X hx).1,w.power_cost,w.pos]

variable [NeZero d]

/-- A point almost fixed by g remains so after smoothing the five directions. -/
theorem Inputs.kept (g : B.Inputs δ) (u : Good B.powers n s) (w : δ ≤ s)
    (hx : matrixOpNorm X ≤ 1) (i : Fin 9) (m : disp (B.G i) X ≤ 9*s) :
    disp (B.G i) (heat B.powers n X) ^ 2 ≤ 2^21*s := by
  have hp := heat_op B.powers n hx
  have t := small_heat u hx
  have a : 0 ≤ s := g.pos.trans w
  have l := (t.mono (show 20*s ≤ 512*s by linarith)).edit u hp
  have v := t.propagate g hp i
  have b := v.mono (show 16*(20*s)+128*δ ≤ 512*s by linarith)
  have r := b.edit u ((act_op _ _).le.trans hp)
  have k := near_fixed ((hsNorm_le_matrixOpNorm X).trans hx) m l r
  exact k.trans (by linarith only [a])

#print axioms near_fixed
#print axioms Inputs.kept

end Base
end
end MIPStar.Connes.Crown
