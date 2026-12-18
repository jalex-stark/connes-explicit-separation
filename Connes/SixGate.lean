module

public import Connes.Weighted.Final
public import Connes.CrownWitness

@[expose] public section
/-! RELATIVE §4. The split cut accepts exactly the signed certificate
already extracted from the finite strategy. The norm excludes zero size. -/
namespace MIPStar.Connes.Weighted

open Crown ThomGame.Analysis
noncomputable section

theorem rows_ne {d k : ℕ} {T : Matrix (Fin d) (Fin k) ℂ} (h : rectHSNorm 1 T = 1) :
    NeZero d := by
  refine ⟨fun e => ?_⟩
  subst d
  have f : T = 0 := by ext i; exact Fin.elim0 i
  simp [f] at h

/-- Two tolerances obtained in a single corner. -/
theorem from_witness (w : Witness (tiny 5600)) :
    ∃ n, NeZero n ∧ ∃ U : Six n, U.Inputs (tiny 5000) (tiny 100) := by
  obtain ⟨d,k,T,u,v,ht,f,g⟩ := w
  letI := rows_ne ht
  exact extract T u v (tiny_pos _).le le_rfl ht f g

#print axioms from_witness

end
end MIPStar.Connes.Weighted
