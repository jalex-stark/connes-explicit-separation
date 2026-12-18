import scratch.connes.CrownPad
import scratch.connes.Move.Main
import scratch.connes.Twins.Complete
import scratch.connes.Lines.Main

/-! FINITE2 `3–8. The two applications produce algebras on exactly the
same padded space, even though every intermediate witness may differ. -/
namespace MIPStar.Connes.Crown

open AltPort
noncomputable section

/-- Regularity in a common dimension, using the finite reconstruction
statement (20) and the stronger analytic estimates (12) through (17). -/
theorem padded_of_ready {d h : ℕ} [NeZero d] [NeZero h]
    (U : Fin h → UnitaryMatrix d) (g : Ready U (tiny 4550)) :
    ∃ A, Regular (fun i => Move.pad d (U i)) A := by
  obtain ⟨n,C,m,R,_,s⟩ := Twins.exists_smooth_pruned g
  letI := R.dim_nonzero
  obtain ⟨D,a⟩ := Lines.reconstruct (d := d) R.W R.partition
    R.partition_nonzero R.dim_le s
  exact Move.transfer U R.W R.Y D a R.partial_isometry R.coverage R.intertwining

/-- The stronger exponent loses no bits to the enlargement because the
last nonlinear comparison in the padded space already gives 1/4. -/
theorem rigid_strong : Rigidity (tiny 19000) := by
  intro d _ B g
  obtain ⟨u,v⟩ := g.fixed
  obtain ⟨A,hA⟩ := padded_of_ready B.H u
  obtain ⟨D,hD⟩ := padded_of_ready B.G v
  rw [← B.pad_h] at hA
  rw [← B.pad_g] at hD
  have m := g.padded.close_quarter (budget (by decide)) hA hD
  rw [B.pad_mark.1,B.pad_mark.2] at m
  exact unpad m

#print axioms padded_of_ready
#print axioms rigid_strong

end
end MIPStar.Connes.Crown
