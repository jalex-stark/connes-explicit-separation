import Connes.GapFormal.RimAdapt

/-! costpacked.tex. Hidden parameters for a row-three word. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]

variable {C : Chart} (W : Vectors F V C) (P : Pairing F V) (d : Diag → F)

namespace Vectors

/-- Plane argument obtained from an index, position, multiplier and private vector (sec:packed). -/
def argument (j : Index) (i : Diag) (a : F) (v : V) :=
  Split.draw (W.basis (C.slot j i)) (C.point j i) a v

/-- First mask coordinate at the chosen incidence (sec:packed). -/
def first (j : Index) (i : Diag) (a : F) (v : V) : V :=
  (W.plane P d (C.slot j i)).u (W.argument j i a v)

section
omit [Fintype F] [CharP F 2] [Fintype V]

/-- Factor the nonzero multiplier out of the plane argument (sec:packed). -/
lemma scale (j : Index) (i : Diag) (a : F) (v : V) :
    W.argument j i a v = a • W.argument j i 1 v := by
  simp only [argument,Split.draw,one_smul]

/-- The second coordinate equals the scaled vector for the chosen index (sec:packed). -/
lemma last (j : Index) (i : Diag) (a : F) (v : V) :
    (W.plane P d (C.slot j i)).w (W.argument j i a v) = a • W.w j := by
  rw [plane,argument,Split.second,basis_site]
  rfl

/-- Evaluate a frequency on the chosen axis under the first mask (sec:packed). -/
lemma special (j : Index) (i : Diag) (a l : F) (v : V) :
    P.form (W.first P d j i a v) (l • W.w j) = l*a*d i := by
  have e := Split.diagonal (W.basis (C.slot j i)) (d ∘ C.idx (C.slot j i)) P
    (C.point j i) a l v
  rw [basis_site,Function.comp_apply,Chart.idx_point] at e
  exact e

end

omit [Fintype F] in
/-- A frequency outside the active span averages to zero (sec:packed). -/
lemma vanish (j : Index) (i : Diag) {a : F} (ha : a ≠ 0) {x : V}
    (hx : ¬expansion F W.w (active C.slots (C.slot j i)) x) :
    (U V).E (fun v => phase (P.form (W.first P d j i a v) x)) = 0 := by
  simp only [first,plane,argument,Split.paired]
  exact Split.outside _ _ _ _ ha (fun h => hx (W.expand _ h))

end Vectors
#print axioms Vectors.special
#print axioms Vectors.vanish
end MIPStar.GapFormal.ScalePrice.Incidence
