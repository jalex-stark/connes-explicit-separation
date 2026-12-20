import Connes.GapFormal.Midpoint
import Connes.GapFormal.Slope180
import Connes.GapFormal.Slope190
import Connes.GapFormal.Slope410
import Connes.GapFormal.Slope775

/-! Dinur/paper/costmoving.tex, eq:ext and eq:displace in diagonal coordinates.
Use the scalar estimate once for each real and imaginary component. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Finset Matrix
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000

variable {t k c : ℝ} {ι : Type} [Fintype ι]

/-- Dual vectors have images u and v under the regularized mean projections (eq:ext). -/
def Feasible (P Q : Op ι) (t k c : ℝ) (u v a b C : ι → ℂ) : Prop :=
  2*t*ip (u-P *ᵥ C) (v-Q *ᵥ C) + (N₂ C - ip (P *ᵥ C) (Q *ᵥ C)) ≤
      k*(ip u (a-Q *ᵥ a) + ip v (b-P *ᵥ b)) ∧
    N₂ (C-(1/2:ℝ) • (u+v)) ≤
      c*((ip u a + ip v b)/2 - N₂ ((1/2:ℝ) • (u+v)))

/-- Expand the real inner product in real and imaginary coordinates (eq:ext). -/
lemma real_pair (x y : ι → ℂ) :
    ip x y = ∑ i, ((x i).re*(y i).re + (x i).im*(y i).im) := by
  simp only [ip,dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]

/-- Scale each complex coordinate by its own real multiplier (eq:ext). -/
def byCoord (p : ι → ℝ) (x : ι → ℂ) (i : ι) := p i • x i

omit [Fintype ι] in
/-- Coordinate scaling acts separately on the two real parts (eq:ext). -/
lemma coord_apply (p : ι → ℝ) (x : ι → ℂ) (i : ι) :
    (byCoord p x i).re = p i * (x i).re ∧ (byCoord p x i).im = p i * (x i).im := by
  simp [byCoord,Complex.real_smul]

/-- Choose a common complex center by applying the scalar inequalities in every real coordinate
(eq:ext). -/
lemma Scalar.arrays (h : Scalar t k c)
    (p q : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Ioc (0:ℝ) 1) (a b : ι → ℂ) :
    let u := byCoord p a
    let v := byCoord q b
    ∃ C : ι → ℂ,
      2*t*ip (u-byCoord p C) (v-byCoord q C) + (N₂ C - ip (byCoord p C) (byCoord q C)) ≤
        k*(ip u (a-byCoord q a) + ip v (b-byCoord p b)) ∧
      N₂ (C-(1/2:ℝ) • (u+v)) ≤
        c*((ip u a + ip v b)/2 - N₂ ((1/2:ℝ) • (u+v))) := by
  have hr (i : ι) (x y : ℝ) : ∃ C : ℝ,
      2*t*(p i*x-p i*C)*(q i*y-q i*C)+(C^2-p i*C*(q i*C)) ≤
        k*(p i*x*(x-q i*x)+q i*y*(y-p i*y)) ∧
      (C-(1/2)*(p i*x+q i*y))^2 ≤
        c*((p i*x*x+q i*y*y)/2-((1/2)*(p i*x+q i*y))^2) := by
    obtain ⟨C,h₁,h₂⟩ := h (p i) (q i) (hp i).1 (hp i).2 (hq i).1 (hq i).2
      (p i*x) (q i*y)
    have ha := (hp i).1
    have hb := (hq i).1
    have e (r w : ℝ) (hw : 0 < w) (a : ℝ) : r/w*(w*a)^2 = r*w*a^2 := by field_simp
    have f (w : ℝ) (hw : 0 < w) (a : ℝ) : (w*a)^2/w = w*a^2 := by field_simp
    rw [e _ _ ha,e _ _ hb] at h₁
    rw [f _ ha,f _ hb] at h₂
    exact ⟨C,by linarith only [h₁],by linarith only [h₂]⟩
  choose R r₁ r₂ using fun i => hr i (a i).re (b i).re
  choose I i₁ i₂ using fun i => hr i (a i).im (b i).im
  refine ⟨fun i => ⟨R i,I i⟩,?_,?_⟩
  · simp only [real_pair,sq_coords,Pi.sub_apply,Complex.sub_re,Complex.sub_im,
      (coord_apply ..).1,(coord_apply ..).2,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [r₁ i,i₁ i]
  · simp only [real_pair,sq_coords,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.real_smul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,(coord_apply ..).1,(coord_apply ..).2,Finset.mul_sum,
      ← sum_add_distrib,Finset.sum_div,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    linarith only [r₂ i,i₂ i]

#print axioms Scalar.arrays
end MIPStar.GapFormal.Moving
