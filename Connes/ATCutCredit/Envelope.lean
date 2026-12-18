module

public import Connes.TightCharge.Linear

@[expose] public section
/-!
# Five correction layers

Rather than propagating the entire previous envelope through every cut,
bound each individual iterate and sum its five possible inputs. The first
threshold is at least 1/2 and the next three are at least 2/3. The last
threshold requires no further propagation.
-/
namespace MIPStar.Connes.ATCutCredit

open ThomGame.Analysis Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v : ℝ}
variable {ι : Type*} [Fintype ι] {p q : CMatrix d}
variable (c : Channel U v)

def weight (j : ℕ) : ℝ := if j = 0 then 2 else 3/2

def layer (c : Channel U v) : ℕ → CMatrix d →ₗ[ℝ] CMatrix d
  | 0 => LinearMap.id
  | j+1 => weight j • ((c.F.restrictScalars ℝ).comp (layer c j))

def expand (c : Channel U v) : CMatrix d →ₗ[ℝ] CMatrix d :=
  ∑ j ∈ Finset.range 5, layer c j

theorem apply_next (j : ℕ) (x : CMatrix d) :
    layer c (j+1) x = weight j • c.F (layer c j x) := rfl

theorem weight_pos (j : ℕ) : 0 < weight j := by unfold weight; split <;> norm_num

theorem layer_pos (hp : 0 ≤ p) (j : ℕ) : 0 ≤ layer c j p := by
  induction j with
  | zero => exact hp
  | succ j ih => exact smul_nonneg (weight_pos j).le (c.pos _ ih)

theorem within (hp : 0 ≤ p) (j : ℕ) (hj : j < 5) : layer c j p ≤ expand c p := by
  rw [expand, LinearMap.sum_apply]
  exact Finset.single_le_sum (f:=fun j => layer c j p) (fun i _ => layer_pos c hp i)
    (Finset.mem_range.mpr hj)

theorem pos (hp : 0 ≤ p) : 0 ≤ expand c p :=
  (layer_pos c hp 0).trans (within c hp 0 (by decide))

theorem extend (hq : 0 ≤ q) {j : ℕ} (hqj : q ≤ layer c j p)
    {s : ℝ} (hs : (weight j)⁻¹ ≤ s) :
    matrixSpectralCut (c.F q) s ≤ layer c (j+1) p := by
  have h := weight_pos j
  have ht := matrixSpectralCut_le_scaled (c.pos _ hq) ((inv_pos.mpr h).trans_le hs)
  have hr := (one_div_le_one_div_of_le (inv_pos.mpr h) hs)
  rw [one_div,one_div,inv_inv] at hr
  rw [apply_next]
  exact ht.trans ((smul_le_smul_of_nonneg_right hr (c.pos _ hq)).trans
    (smul_le_smul_of_nonneg_left (FineCut.mono c hqj) h.le))

theorem value : expand c 1 = (69/4:ℝ) • (1:CMatrix d) := by
  have h (j : ℕ) (r : ℝ) (hr : layer c j 1 = r • (1:CMatrix d)) :
      layer c (j+1) 1 = (weight j*r) • (1:CMatrix d) := by
    have he : c.F (r • (1:CMatrix d)) = r • (1:CMatrix d) := by
      rw [←Complex.coe_smul,map_smul,c.unital]
    rw [apply_next,hr,he,mul_smul]
  have h0 : layer c 0 1 = (1:ℝ) • (1:CMatrix d) := (one_smul ℝ _).symm
  have h1 := h 0 _ h0
  have h2 := h 1 _ h1
  have h3 := h 2 _ h2
  have h4 := h 3 _ h3
  rw [expand,LinearMap.sum_apply]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h4,h3,h2,h1,h0,←add_smul]
  norm_num [weight]

theorem total (P : ι → CMatrix d) (hs : (∑ i, P i) ≤ 1) :
    (∑ i, expand c (P i)) ≤ (69/4:ℝ) • (1:CMatrix d) := by
  have h := pos c (sub_nonneg.mpr hs)
  rwa [map_sub,value,map_sum,sub_nonneg] at h

theorem marker [NeZero d] [NeZero h] (hv : 0 < v) :
    ∃ A : CMatrix d, 0 ≤ A ∧ (normalizedTrace A).re ≤ 69/4 * (16/5*v^2) ∧
      ∀ p q : CMatrix d, IsStarProjection p → IsStarProjection q → q ≤ expand c p →
        matrixCoordinateEnergy U (c.F q) ≤ (normalizedTrace (A*p)).re := by
  obtain ⟨w⟩ := Gauge.cost c hv
  obtain ⟨A,ha,hA⟩ := Charge.positive (w.D.comp (expand c))
    (fun _ hx => w.posD _ (pos c hx))
  refine ⟨A,ha,?_,?_⟩
  · have ht := hA 1 (IsStarProjection.one (R := CMatrix d)).isSelfAdjoint
    rw [mul_one,LinearMap.comp_apply,value,map_smul,smul_eq_mul] at ht
    exact ht.le.trans (mul_le_mul_of_nonneg_left w.massD (by norm_num))
  intro p q hp hq hle
  rw [hA p hp.isSelfAdjoint, LinearMap.comp_apply]
  have hh := w.energy q hq.nonneg
  rw [hq.isIdempotentElem.eq] at hh
  exact hh.trans (Gauge.mono w.posD hle)

end
end MIPStar.Connes.ATCutCredit
