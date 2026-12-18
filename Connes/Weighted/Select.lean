module

public import Connes.Weighted.Bundle
public import Connes.Weighted.Pick

@[expose] public section
/-! One initial corner pays for all the later trajectories. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {D P : CMatrix d} {B : Base d} {ε : ℝ}

/-- Initial cost and reserve, relative to the selected corner. -/
structure Start (B : Base d) (P : CMatrix d) : Prop where
  proj : IsStarProjection P
  pos : 0 < hsNorm P
  energy : Real.sqrt (cost B.G P) ≤ budget 2760 (hsNorm P)
  aux : disp B.z P ≤ budget 2760 (hsNorm P)
  paid : Paid B (2^26) (2^14) (budget 5480 (hsNorm P)) P

theorem Basic.select [NeZero d] (h : Basic B D ε) (hD : IsSelfAdjoint D)
    (ha : hsNorm D = 1) (he : ε ≤ tiny 5585) : ∃ P, Start B P := by
  let U : Option (Fin 9) → UnitaryMatrix d := fun j => j.elim B.z B.G
  have hu : ∀ i, disp (U i) D ≤ 7*ε := by
    rintro (_ | i)
    · exact h.z.trans (by linarith only [h.pos])
    · exact h.moveG i
  have hm : (Fintype.card (Option (Fin 9)):ℝ)*(2*(7*ε)) ≤ tiny (2760*2+2) := by
    apply le_trans _ (tiny_mul (m:=8) (n:=5585) (by decide))
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
    simp only [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    linarith only [h.pos]
  have hn : charge B (2^26) (2^14) (D^2) ≤ tiny (5480*2+2) :=
    (h.charge_bound le_rfl le_rfl hD he).trans (tiny_anti (by decide))
  obtain ⟨P,hp,hpos,hv,hq⟩ := pick (m:=2760) (n:=5480)
    (show IsHermitian D from hD) ha U hu (charge B (2^26) (2^14))
    (fun X => charge_nonneg _ _ _) hm hn
  refine ⟨P,hp,hpos,?_,hv none,paid_of_charge hp.nonneg hq⟩
  exact (cost_sup _ _ (fun i => hv (some i))).trans
    (half_le_self (budget_nonneg _ hpos.le))

#print axioms Basic.select
end MIPStar.Connes.Weighted
