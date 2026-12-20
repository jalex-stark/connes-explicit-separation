import Connes.GapFormal.RampOperator

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. First and second moments
of an arbitrary finite mixture of spectral cutoffs. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

open Channel
variable {A : Type} [Fintype A] (d : Draw A)

/-- The noncommutative square in eq:scalederivative splits at the mean. -/
lemma mean_spread (Y : A → Op ι) :
    d.E (fun i => tr ((Y i - mix d.w Y)^2)) =
    d.E (fun i => tr ((Y i)^2)) - tr ((mix d.w Y)^2) := by
  have r : d.E (fun i => tr (Y i * mix d.w Y)) = tr (mix d.w Y * mix d.w Y) := by
    rw [← mixed_trace,m_right]
  have l : d.E (fun i => tr (mix d.w Y * Y i)) = tr (mix d.w Y * mix d.w Y) := by
    rw [← mixed_trace,m_left]
  simp only [pow_two,Matrix.mul_sub,Matrix.sub_mul,tr_sub,Draw.sub,Draw.const,r,l]
  ring

variable {X : A → Op ι} (a : ∀ i, 0 ≤ X i)

/-- The first matrix moment in eq:scalederivative is the averaged cutoff. -/
def meanCut := bary d fun i => J (a i)

/-- Trace of the mean square, before the matrices are averaged (eq:scalederivative). -/
def squareCut (u : ℝ) := d.E (fun i => tr ((J (a i) u)^2))

/-- The common first-moment bound controls the square integral in eq:scalederivative. -/
lemma square_cont : Continuous (fun u => volumeWeight u * squareCut d a u) := by
  have e (i) : Continuous (fun u => volumeWeight u * tr ((J (a i) u)^2)) := by
    have k := continuous_tr (path_square (path_J (a i)))
    simpa only [tr_smul] using k
  simp only [squareCut,Draw.E,Finset.mul_sum]
  apply continuous_finset_sum
  intro i _
  simp_rw [mul_left_comm (volumeWeight _) (d.w i)]
  exact continuous_const.mul (e i)

/-- Cross-check the integrated first and second moments for a finite law using
one quadrature rule exact for the linear combination in eq:scalederivative. -/
theorem mean_moments (l r : ℝ) :
    (∫ u in (0:ℝ)..1, volumeWeight u * (l*tr (meanCut d a u) + r*squareCut d a u)) =
    (l*(37/32) + r*(74/69)) * d.E (fun i => tr ((X i)^2)) := by
  let φ := fun u => l*tr (meanCut d a u) + r*squareCut d a u
  have c : Continuous (fun u => volumeWeight u * φ u) := by
    have p := continuous_tr (bary_path d (fun i => path_J (a i))).weighted
    simp only [tr_smul] at p
    simp only [φ,mul_add,mul_left_comm (volumeWeight _) l,mul_left_comm (volumeWeight _) r]
    exact (continuous_const.mul p).add (continuous_const.mul (square_cont d a))
  let s := fun j : A × ι => eig (a j.1) j.2
  obtain ⟨Q,k,e⟩ := exact_grid s φ (fun j => eig_nonneg _ _) c
  have ki (i) : Fits Q (eig (a i)) := k.sub (fun j => (i,j))
  have h : Q.avg (fun u => tr (meanCut d a u)) = 37/32 * d.E (fun i => tr ((X i)^2)) := by
    simp only [meanCut,bary,mixed_trace,Grid.draw,← Draw.scale]
    exact d.cong fun i => trace_first _ (ki i)
  have b : Q.avg (squareCut d a) = 74/69 * d.E (fun i => tr ((X i)^2)) := by
    unfold squareCut
    simp only [Grid.draw,← Draw.scale]
    exact d.cong fun i => trace_second _ (ki i)
  rw [← e]
  unfold φ
  rw [Grid.add,Grid.mul,Grid.mul,h,b]
  ring

#print axioms mean_spread
#print axioms mean_moments
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
