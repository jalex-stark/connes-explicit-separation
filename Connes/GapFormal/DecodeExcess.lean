import Connes.GapFormal.DecodeAtoms

/-! costrank.tex. Collision error for a random observation of a report. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill


variable (p : Draw B) (q : Draw ι) (φ : ι → B → A) {d : ℝ}

/-- Bound the average weight in the observed fiber of an input atom (sec:directions). -/
lemma random_fibre (h : HS.Collision q φ d) (i : B) :
    q.E (fun t => (p.map (φ t)).w (φ t i)) ≤ d + (1-d)*p.w i := by
  simp only [← atom_mean,q.flip p]
  have k (j : B) : q.E (fun t => if φ t j = φ t i then 1 else 0) ≤
      d+(1-d)*(if j = i then 1 else 0) := by
    by_cases e : j = i
    · simp only [e,ite_true,q.const,mul_one]; linarith
    · simpa only [if_neg e,mul_zero,add_zero] using h j i e
  simpa only [p.add,p.scale,p.const,atom_self] using p.mono k

/-- Control the gain in collision mass by the pairwise collision bound (sec:directions). -/
theorem random_excess (h : HS.Collision q φ d) :
    q.E (fun t => mass (p.map (φ t)).w) - mass p.w ≤ d*(1-mass p.w) := by
  have k := p.mono (random_fibre p q φ h)
  simp only [p.add,p.scale,p.const,atom_mass] at k
  simp only [map_mass,q.flip p]
  linarith only [k]

/-- The mean sorted image retains the squared mass of the original law (sec:directions). -/
theorem random_sorted :
    mass p.w ≤ mass (meanV q (fun t => down (left B (p.map (φ t)).w))) := by
  have k := q.mono (fun t => sorted_map p (φ t))
  rw [q.const,avg_inner] at k
  have u := dist_pos (meanV q (fun t => down (left B (p.map (φ t)).w)))
    (down (right (A:=A) p.w))
  rw [dist_eq,down_mass,right_mass] at u
  linarith only [k,u]

#print axioms random_excess
#print axioms random_sorted
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
