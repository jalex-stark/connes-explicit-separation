import scratch.connes.SixPrecision
import scratch.connes.FineCut.Sharp
import scratch.connes.Accel.Balanced

/-! RELATIVE §7. Two rounds of spectral trimming, with the balanced
source for extracting the six-entry approximation. -/
namespace MIPStar.Connes.Crown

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

end MIPStar.Connes.Crown
