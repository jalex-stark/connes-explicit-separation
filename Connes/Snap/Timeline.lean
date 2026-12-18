module

public import Connes.QuickMatch.Pooled
public import Connes.Snap.Energy
public import Connes.CrownWeak

@[expose] public section
/-! Compare the lazy one-step form with the short-time form. -/
namespace MIPStar.Connes.Snap
open ThomGame.Analysis Crown Terminal
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {m h : ℕ} [NeZero m] [NeZero h] (W : Fin h → UnitaryMatrix m)

omit [NeZero m] [NeZero h] in
theorem energy_eq (n : ℕ) (X : CMatrix m) :
    matrixChannelEnergy (heat W n) X = (metric m).dot X (X - heat W n X) := by
  rw [Form.sub',metric_self,metric_complex,matrixChannelEnergy]

theorem upper (n : ℕ) (X : CMatrix m) :
    matrixChannelEnergy (heat W n) X ≤ (n:ℝ)*matrixCoordinateEnergy W X := by
  rw [energy_eq]
  exact (Lines.form_bounds W n X).2

theorem lower {n : ℕ} (hn : 2 ≤ n) (X : CMatrix m) :
    matrixCoordinateEnergy W X ≤ matrixChannelEnergy (heat W n) X := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  let M := matrixLazyMarkov W
  have he : heat W (2+k) X = M (heat W k (M X)) := by
    rw [Nat.add_comm,heat,pow_succ',Module.End.mul_apply,pow_succ,Module.End.mul_apply]
  rw [energy_eq,he,← cost_egy,← cost_dot,Form.sub',Form.sub',← Thermal.adj W X (heat W k (M X))]
  have hu := Lines.form_pos W k (M X)
  rw [Form.sub',metric_self] at hu
  exact sub_le_sub_left (le_trans (sub_nonneg.mp hu) (Thermal.firm W X)) _

end
end MIPStar.Connes.Snap
