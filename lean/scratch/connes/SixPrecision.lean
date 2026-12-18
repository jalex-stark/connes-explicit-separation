import scratch.connes.SixGate
import scratch.connes.Accel.Average
import scratch.connes.Accel.Six
import scratch.connes.Refine.Reconstruct
import scratch.connes.Ease.Main

/-! RELATIVE §6. Couple the refined overlap estimate to the two different
errors of the transported algebra. Both reconstructions use the same
additional dimension. Only one weak estimate is needed on the lamp. -/
namespace MIPStar.Connes.Crown

open AltPort
noncomputable section

/-- Reconstruction on the smaller padded dimension. -/
def Gives (r : ℕ) : Prop :=
  ∀ {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d),
    Ready U (tiny r) → ∃ A, Ease.Regular (fun i => Ease.pad d (U i)) A

theorem gives520 : Gives 520 := by
  intro d h _ _ U g
  obtain ⟨m,hm,W,Y,D,e,u,c,t⟩ := Refine.reconstruct U g le_rfl
  exact Ease.transfer U W Y D e u c t

variable {r : ℕ}

theorem Gives.rigid (f : Gives r) (up : r ≤ 3800) : Rigidity (tiny (r+86)) := by
  intro d _ B g
  obtain ⟨u,v⟩ := Accel.base_tight g up le_rfl
  obtain ⟨A,a⟩ := f B.H u
  obtain ⟨D,b⟩ := f B.G v
  exact Ease.four g (tiny_anti (by omega)) a b

theorem Gives.refute (f : Gives r) (up : r ≤ 1919) {d : ℕ} [NeZero d]
    {B : Weighted.Six d} (g : B.Inputs (tiny (r+81)) (tiny 15)) : False := by
  obtain ⟨u,v⟩ := Accel.six_tight (r := r) g.toUnsigned.toStrong (by omega) le_rfl
  obtain ⟨A,a⟩ := f B.H u
  obtain ⟨D,b⟩ := f B.G v
  exact Ease.impossible g (tiny_anti (by omega)) le_rfl a b

theorem Gives.average (f : Gives r) (up : r ≤ 1919) :
    ¬ Witness (tiny (r+206)) := by
  rintro ⟨d,k,T,u,v,ht,h,g⟩
  letI := Weighted.rows_ne ht
  obtain ⟨m,hm,B,q⟩ := Accel.extract_average (r+81) 15 (by omega) (by omega) (by omega)
    T u v (tiny_pos _).le le_rfl ht h g
  exact f.refute up q

theorem rigid_precision : Rigidity (tiny 606) := gives520.rigid (by decide)

theorem no_precision : ¬ Witness (tiny 726) := gives520.average (by decide)

#print axioms gives520
#print axioms rigid_precision
#print axioms no_precision

end
end MIPStar.Connes.Crown
