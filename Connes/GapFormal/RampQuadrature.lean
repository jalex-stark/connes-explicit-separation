import Connes.GapFormal.RampGrid
import Connes.GapFormal.RampIntegral

/-! Finite quadrature for costscaleprice.tex with the signed cost. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}
open Bill Connes.Dinur.BridgeLift
variable {I : Type}

/-- Choose a single finite quadrature rule exact on all moments and the signed cost
(sec:scaleprice). -/
theorem exact_grid [Fintype I] (s : I → ℝ) (φ : ℝ → ℝ) (h : ∀ i, 0 ≤ s i)
    (c : Continuous (fun u => volumeWeight u * φ u)) :
    ∃ Q : Grid, Fits Q s ∧ Q.avg φ = ∫ u in (0:ℝ)..1, volumeWeight u * φ u := by
  classical
  obtain ⟨n,w,z,p,l,m⟩ := finite_integral _ (family_cont s φ h c).continuousOn
  let Q : Grid := ⟨n,z,fun j => w j * volumeWeight (z j),l,fun j =>
    mul_nonneg (p j) (weight_nn (l j))⟩
  refine ⟨Q,⟨h,?_,?_⟩,?_⟩
  · intro i
    have e := first (root_pos (h i))
    rw [tenth (h i)] at e
    refine Eq.trans ?_ ((m (.inl i)).trans e)
    exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
  · intro i j
    refine Eq.trans ?_ (m (.inr (.inl (i,j))))
    exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
  refine Eq.trans ?_ (m (.inr (.inr ())))
  exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

variable {Q : Grid} {s : I → ℝ}

/-- Recover the square moment from the mixed moments (sec:scaleprice). -/
lemma Fits.square (m : Fits Q s) (i : I) :
    Q.avg (fun u => cut (s i) u ^ 2) = 74/69 * (s i)^2 := by
  simp_rw [sq,m.joint,same (root_pos (m.pos i)),tenth (m.pos i),sq]

/-- Restrict an exact rule to any reindexed subfamily (sec:scaleprice). -/
lemma Fits.sub {J : Type} (m : Fits Q s) (f : J → I) : Fits Q (fun j => s (f j)) :=
  ⟨fun j => m.pos (f j),fun j => m.mass (f j),fun i j => m.joint (f i) (f j)⟩

#print axioms exact_grid
#print axioms Fits.square
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
