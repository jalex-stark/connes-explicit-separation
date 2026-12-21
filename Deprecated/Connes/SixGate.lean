import Connes.SixGate
import Deprecated.Connes.Weighted.Final
import Deprecated.Connes.CrownWitness

/-! Declarations formerly in `Connes.SixGate` that no main theorem uses. -/

/-! RELATIVE §4. The split cut accepts exactly the signed certificate
already extracted from the finite strategy. The norm excludes zero size. -/
namespace MIPStar.Connes.Weighted

open Crown AltPort
noncomputable section

/-- Two tolerances obtained in a single corner. -/
theorem from_witness (w : Witness (tiny 5600)) :
    ∃ n, NeZero n ∧ ∃ U : Six n, U.Inputs (tiny 5000) (tiny 100) := by
  obtain ⟨d,k,T,u,v,ht,f,g⟩ := w
  letI := rows_ne ht
  exact extract T u v (tiny_pos _).le le_rfl ht f g

#print axioms from_witness

end
end MIPStar.Connes.Weighted
