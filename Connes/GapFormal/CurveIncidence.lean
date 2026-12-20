import Connes.GapFormal.CurveLines

/-! Dinur/paper/costdirections.tex. A nonzero linear frequency
survives at most seventeen curve directions, including on any
injectively indexed subset. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

variable (f : Dual F (Point F))

/-- Coefficients of a linear frequency on the coordinate basis (sec:directions). -/
def weights : Point F := fun i => f (Pi.single i 1)

/-- Expand a linear frequency in the coordinate basis (sec:directions). -/
lemma form_at (x : Point F) : f x = ∑ i, weights f i*x i := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum,map_smul,smul_eq_mul,weights,mul_comm]

/-- A frequency on the curve is a degree-at-most-seventeen evaluation (sec:directions). -/
lemma eval_dir (s : F) : f (direction s) = evalAt (n:=17) s (weights f) := by
  rw [evaluate,form_at]
  rfl

/-- A nonzero frequency gives a nonzero coefficient polynomial (sec:directions). -/
lemma nonzero (h : f ≠ 0) : poly (n:=17) (weights f) ≠ 0 := by
  intro he
  have z (i : Fin 18) : weights f i = 0 := by
    rw [← coeff_at (n:=17) (weights f) i,he,Polynomial.coeff_zero]
  apply h
  apply LinearMap.ext
  intro x
  simp [form_at f x,z]

variable [Fintype F]

/-- At most seventeen directions annihilate a nonzero frequency (sec:directions). -/
lemma roots (h : f ≠ 0) : #{s : F | f (direction s) = 0} ≤ 17 := by
  simp only [eval_dir,evalAt]
  exact root_set (nonzero f h) (poly_degree _)

/-- Enumerate the dual space of a finite vector space (sec:directions). -/
scoped instance dualSpace (K V : Type) [Field K] [AddCommGroup V]
    [Module K V] [Fintype V] : Fintype (Dual K V) := dualEnum K V

variable [CharP F 2]
/-- Walsh probe corresponding to the intercept map at one slope (sec:directions). -/
def probe (s : F) : Probe (walsh F (Tail F)) (walsh F (Point F)) :=
  linearProbe (base s) (base_onto s)

/-- A frequency visible through the intercept probe must kill the direction (sec:directions). -/
lemma hit {s : F} (h : (probe s).hits f) : f (direction s) = 0 := by
  obtain ⟨g,rfl⟩ := h
  change g (base s (direction s)) = 0
  rw [direction_mem,map_zero]

omit [CharP F 2] [Fintype F] in
/-- Convert a support count into a uniform indicator bound (sec:directions). -/
lemma fraction {Ω : Type} [Fintype Ω] (p : Ω → Prop) {k : ℕ}
    (h : #{o | p o} ≤ k) : mean (fun o => bit (p o)) ≤ (k:ℝ)/Fintype.card Ω := by
  simp only [mean,bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

/-- Bound the incidence fraction for any injectively indexed set of slopes (sec:directions). -/
theorem incidence {Ω : Type} [Fintype Ω] {v : Ω → F} (h : Function.Injective v) :
    Probe.Incidence (fun o => probe (v o)) (17/Fintype.card Ω) := by
  intro j hj
  have sub : (univ.filter fun o => (probe (v o)).hits j).image v ⊆
      univ.filter (fun s => j (direction s) = 0) := by
    intro s hs
    obtain ⟨o,ho,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_univ _,hit _ (mem_filter.mp ho).2⟩
  have e := (card_le_card sub).trans (roots j hj)
  rw [card_image_of_injective _ h] at e
  simpa only [Nat.cast_ofNat] using fraction (fun o => (probe (v o)).hits j) e

#print axioms roots
#print axioms hit
#print axioms incidence
end MIPStar.GapFormal.ScalePrice.Curve
