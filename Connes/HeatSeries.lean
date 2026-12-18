module

public import Connes.HeatCircle

@[expose] public section
/-! HEAT §2. Compare the five inputs with the expanded 95-letter average. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown Crown.Grid Finset Weighted
variable {d : ℕ} {L : Fin 5 → UnitaryMatrix d} {U : Fin 95 → UnitaryMatrix d} {δ : ℝ}

structure Series (L : Fin 5 → UnitaryMatrix d) (U : Fin 95 → UnitaryMatrix d) (δ : ℝ) :
    Prop where
  eq : ∀ f : UnitaryMatrix d → ℝ, ∑ i, f (U i) = ∑ i, ∑ n : F, f (L i ^ n.val)
  order : ∀ i, Near δ (L i ^ 19) 1

theorem base_series {B : Base d} (g : B.Inputs δ) : Series B.H B.powers δ :=
  ⟨B.sum_pow,g.orders⟩

theorem six_series {B : Six d} (g : B.Strong δ) : Series B.H B.powers δ :=
  ⟨SixGap.sum_pow B,SixGap.orders g⟩

noncomputable def totalFive (L : Fin 5 → UnitaryMatrix d) (X : CMatrix d) :=
  ∑ i, disp (L i) X ^ 2

theorem total_eq (X : CMatrix d) : totalFive L X = 20*cost L X := by
  unfold totalFive
  rw [cost_sum]
  norm_num

namespace Series
variable (a : Series L U δ)
include a

theorem upper (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    cost U X ≤ 8/5*totalFive L X + 16*δ^2 := by
  have t := sum_le_sum (s:=univ) (fun i _ => total_radius _ X (a.order i) hx)
  rw [← a.eq (fun z => disp z X ^ 2),sum_add_distrib,← mul_sum,cost_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  norm_num at t
  unfold totalFive
  linarith only [t]

theorem lower (X : CMatrix d) :
    18*totalFive L X ≤ 1520*cost U X := by
  have t := sum_le_sum (s:=univ) (fun i _ => adjacent (L i) X)
  rw [← mul_sum,← mul_sum,← a.eq (fun z => disp z X ^ 2),cost_sum U X] at t
  norm_num at t
  unfold totalFive
  linarith only [t]

theorem after {q : ℝ} {Y : CMatrix d} (h : Real.sqrt (cost U Y) ≤ 15*q) :
    totalFive L Y ≤ (138*q)^2 := by
  linarith only [a.lower Y,cost_upper h,sq_nonneg q]

end Series

#print axioms Series.upper
#print axioms Series.after
end MIPStar.Connes.Heat
