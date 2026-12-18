import scratch.connes.AltSpectral
import scratch.connes.AltPort.MatrixALTInternality

/-! ALT main:internality, arXiv:2609.37761. Apply the fully proved
matrix spectral-gap theorem in the GYZ formalization to arbitrary bounded
unitary representatives, including those without coordinate unitarity. -/
namespace MIPStar.ConnesALT

open Connes.AltPort Filter
open scoped Matrix.Norms.L2Operator

/-- The complete representative-level internality implication. -/
theorem internality : Internality := by
  intro d _ ω hω h _ u hu κ hp hq g
  have hd (n : ℕ) := Nat.pos_of_ne_zero (NeZero.ne (d n))
  obtain ⟨U,r⟩ := rep_of_unitary hu
  obtain ⟨A,_,ha⟩ := exists_matrixALT_internal_relative_commutant d U hd ω hω κ
    (r.spectral hd hp hq g)
  refine ⟨A,fun x hx => ?_⟩
  let X : BoundedMatrixSequence d := ⟨x,hx.bundle⟩
  change Central ω u X.val ↔ Inside ω A X.val
  rw [r.central_iff,inside_iff,ha]

#print axioms internality

end MIPStar.ConnesALT
