import Connes.GapFormal.RampApproximation

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Trace errors without
commutation of the hard and soft averages. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

/-- Pass two-sided scalar error through the soft functional calculus and test
against any positive matrix, as required on the hard side of eq:scalederivative. -/
theorem trace_error {X Y : Op ι} (a : 0 ≤ X) (b : X ≤ 1) (d : 0 ≤ Y)
    {f g v : ℝ → ℝ} {ε : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ ε * v x) :
    |tr (Y * fc a f) - tr (Y * fc a g)| ≤ ε * tr (Y * fc a v) := by
  have k (s t : ℝ → ℝ) (l : ∀ x ∈ Icc (0:ℝ) 1, s x - t x ≤ ε * v x) :
      tr (Y * fc a s) - tr (Y * fc a t) ≤ ε * tr (Y * fc a v) := by
    have o : fc a (s-t) ≤ fc a (ε • v) :=
      fc_le a fun i => l _ ⟨eig_nonneg a i,spectrum_upper a b i⟩
    have w := HS.bound_right o d
    rwa [map_sub,Matrix.mul_sub,tr_sub,map_smul,Matrix.mul_smul,tr_smul] at w
  exact abs_sub_le_iff.mpr ⟨k f g fun x hx => (abs_sub_le_iff.mp (h x hx)).1,
    k g f fun x hx => (abs_sub_le_iff.mp (h x hx)).2⟩

/-- The scalar error in eq:scalederivative is proportional to the eigenvalue. -/
lemma euler_error {p r b q f : ℝ → ℝ} {ε : ℝ} (d : Primitive p r)
    (c : ContinuousOn q (Icc (0:ℝ) 1))
    (e : ∀ x ∈ Icc (0:ℝ) 1, b x = ∫ y in (0:ℝ)..x, q y)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x = x*q x - powerRatio*b x)
    (a : ∀ x ∈ Icc (0:ℝ) 1, |r x - q x| ≤ ε)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |eulerTerm p r x - f x| ≤ (ε*(1+powerRatio))*x := by
  have t : 0 ≤ powerRatio := by norm_num [powerRatio,Bill.t]
  have l : eulerTerm p r x - f x = x*(r x-q x) - powerRatio*(p x-b x) := by
    rw [h x hx]
    change r x * x - powerRatio * p x - _ = _
    ring
  rw [l]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg t]
  refine (add_le_add (mul_le_mul_of_nonneg_left (a x hx) hx.1)
    (mul_le_mul_of_nonneg_left (primitive_error d c e a x hx) t)).trans_eq ?_
  ring

/-- First moments dominate the weighted error on the soft side of eq:scalederivative. -/
lemma soft_error (m : Path G Z) {f g : ℝ → ℝ} {ε : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ ε*(1+powerRatio)*x)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    |softSide m f u - softSide m g u| ≤
      ε * ((1+powerRatio) * (volumeWeight u * tr (G u))) := by
  have k := trace_error (v := id) (m.pos u) (m.le u hu.1) (zero_le_one : (0:Op ι) ≤ 1) h
  rw [fc_id,Matrix.one_mul,Matrix.one_mul,Matrix.one_mul] at k
  rw [softSide,softSide,← mul_sub,abs_mul,abs_of_nonneg (weight_nn hu)]
  exact (mul_le_mul_of_nonneg_left k (weight_nn hu)).trans_eq (by ring)

/-- The hard trace is the integrable control on the other side of eq:scalederivative. -/
lemma hard_error (m : Path G Z) {f g : ℝ → ℝ} {ε : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ ε)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    |hardSide m f u - hardSide m g u| ≤ ε * (volumeWeight u * tr (Z u)) := by
  have k := trace_error (v := 1) (ε := ε) (f := f) (g := g) (m.pos u) (m.le u hu.1)
    (m.hard u) (fun x hx => by simpa only [Pi.one_apply,mul_one] using h x hx)
  rw [map_one,Matrix.mul_one] at k
  rw [hardSide,hardSide,← mul_sub,abs_mul,abs_of_nonneg (weight_nn hu)]
  exact (mul_le_mul_of_nonneg_left k (weight_nn hu)).trans_eq (by ring)

#print axioms trace_error
#print axioms euler_error
#print axioms soft_error
#print axioms hard_error
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
