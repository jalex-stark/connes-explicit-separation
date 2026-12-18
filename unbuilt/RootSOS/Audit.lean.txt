import scratch.connes.RootSOS.Gap

/-! Standalone checks of all coefficient equalities and Gram positivity for the
explicit integer matrix. The data presented to Lean include both witnesses. -/

namespace MIPStar.Connes.RootSOS

open Witness

/-- Conservation of the full augmented residual, with arbitrary test values. -/
theorem certificate_coeff (f : ℕ → ℝ) :
    (∑ i : Idx, ∑ j : Idx, (cert.coeff i j : ℝ) * f (cert.label i j)) = 0 :=
  Rows.collect (A := cert) rowsChecked f

/-- Integer cancellation for each individual word representative. -/
theorem certificate_cancel (k : ℕ) :
    (∑ i : Idx, ∑ j : Idx, if cert.label i j = k then cert.coeff i j else 0) = 0 := by
  have h := certificate_coeff (fun j => if j = k then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  exact_mod_cast h

/-- Positive semidefiniteness with coefficients evaluated at arbitrary vectors. -/
theorem certificate_psd {V : Type*} [AddCommGroup V] [Module ℝ V] {B : Form V}
    (hb : Positive B) (v : Core → V) :
    0 ≤ ∑ i : Core, ∑ j : Core, cert.gram i j * B (v i) (v j) :=
  Factor.positive (A := cert) factorChecked hb v

#print axioms certificate_coeff
#print axioms certificate_cancel
#print axioms certificate_psd
#print axioms exact_gap
#print axioms unsigned_orbit_gap
#print axioms unsigned_conjugation_gap
#print axioms unsigned_markov_gap

end MIPStar.Connes.RootSOS
