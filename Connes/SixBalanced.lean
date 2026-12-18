module

public import Connes.SixGate
public import Connes.Accel.Six
public import Connes.Ease.Main
public import Connes.FineCut.Sharp
public import Connes.Accel.Balanced

@[expose] public section
/-! RELATIVE §7. Two rounds of spectral trimming, with the balanced
source for extracting the six-entry approximation. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis
noncomputable section

/-- Reconstruction on the smaller padded dimension. -/
def Gives (r : ℕ) : Prop :=
  ∀ {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d),
    Ready U (tiny r) → ∃ A, Ease.Regular (fun i => Ease.pad d (U i)) A

theorem Gives.rigid {r : ℕ} (f : Gives r) (up : r ≤ 3800) : Rigidity (tiny (r+86)) := by
  intro d _ B g
  obtain ⟨u,v⟩ := Accel.base_tight g up le_rfl
  obtain ⟨A,a⟩ := f B.H u
  obtain ⟨D,b⟩ := f B.G v
  exact Ease.four g (tiny_anti (by omega)) a b

theorem Gives.refute {r : ℕ} (f : Gives r) (up : r ≤ 1919) {d : ℕ} [NeZero d]
    {B : Weighted.Six d} (g : B.Inputs (tiny (r+81)) (tiny 15)) : False := by
  obtain ⟨u,v⟩ := Accel.six_tight (r := r) g.toUnsigned.toStrong (by omega) le_rfl
  obtain ⟨A,a⟩ := f B.H u
  obtain ⟨D,b⟩ := f B.G v
  exact Ease.impossible g (tiny_anti (by omega)) le_rfl a b

theorem gives372 : Gives 372 := by
  intro d h _ _ U g
  obtain ⟨m,hm,W,Y,D,e,u,c,t⟩ := FineCut.sharp U g le_rfl
  exact Ease.transfer U W Y D e u c t

theorem Gives.balanced {r : ℕ} (f : Gives r) (up : r ≤ 1919) :
    ¬ Witness (tiny (r+196)) := by
  rintro ⟨d,k,T,u,v,ht,h,g⟩
  letI := Weighted.rows_ne ht
  obtain ⟨m,hm,B,q⟩ := Accel.extract_balanced (r+81) 15 (by omega) (by omega) (by omega)
    T u v (tiny_pos _).le le_rfl ht h g
  exact f.refute up q

theorem rigid_balanced : Rigidity (tiny 458) := gives372.rigid (by decide)

theorem no_balanced : ¬ Witness (tiny 568) := gives372.balanced (by decide)

#print axioms gives372
#print axioms rigid_balanced
#print axioms no_balanced

end
end MIPStar.Connes.Crown
