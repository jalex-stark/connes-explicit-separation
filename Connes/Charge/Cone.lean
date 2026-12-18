module

public import Connes.Charge.Positive
public import Connes.GyzInterface
public import Connes.Charge.Separate

/-!
# A matrix defect majorizing all tests at once

The hypothesis concerns aggregate tests whose covariance is bounded by
the identity. Convex combinations correspond to multiplying test matrices
by square roots of their weights. The additional PSD slack in the first
coordinate forces positivity of the separating functional.
-/

@[expose] public section
namespace MIPStar.Connes.Charge

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {m : ℕ} {b : ℝ} {Q : CMatrix m → Prop} {f : CMatrix m → ℝ}

structure Family (Q : CMatrix m → Prop) (f : CMatrix m → ℝ) (b : ℝ) : Prop where
  origin : Q 0
  pos : ∀ X, Q X → 0 ≤ X
  scale : ∀ X t, Q X → 0 ≤ t → Q ((t:ℝ) • X)
  quad : ∀ X (t : ℝ), f (t • X) = t^2 * f X
  bound : ∀ {ι : Type} [Fintype ι] (X : ι → CMatrix m), (∀ i, Q (X i)) →
    (∑ i, X i * X i) ≤ 1 → (∑ i, f (X i)) ≤ b

def tests (Q : CMatrix m → Prop) (f : CMatrix m → ℝ) : Set (CMatrix m × ℝ) :=
  {z | ∃ X, Q X ∧ X*X ≤ z.1 ∧ z.2 = f X}

set_option maxHeartbeats 600000 in
private theorem norm_bound {A : CMatrix m} (hp : 0 ≤ A) {r : ℝ} (hr : ‖A‖ < r) :
    A ≤ r • (1:CMatrix m) := by
  have hh := IsSelfAdjoint.le_algebraMap_norm_self (a := A) hp.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one] at hh
  exact hh.trans (smul_le_smul_of_nonneg_right hr.le zero_le_one)

namespace Family

variable (p : Family Q f b)
include p

theorem zero : f 0 = 0 := by simpa using p.quad 0 0

theorem excess (hb : 0 < b) {ι : Type} [Fintype ι] (X : ι → CMatrix m) (hX : ∀ i, Q (X i))
    {A : CMatrix m} (ha : (∑ i, X i * X i) ≤ A) : (∑ i, f (X i)) ≤ b * ‖A‖ := by
  have hp : 0 ≤ A := le_trans (Finset.sum_nonneg (fun i _ => by
    simpa only [(p.pos _ (hX i)).isSelfAdjoint.star_eq] using star_mul_self_nonneg (X i))) ha
  by_contra! hu
  obtain ⟨r,hr,hl⟩ := exists_between ((lt_div_iff₀' hb).mpr hu)
  have hr' : 0 < r := (norm_nonneg _).trans_lt hr
  have ht := norm_bound hp hr
  let t := (Real.sqrt r)⁻¹
  have he : t * t = r⁻¹ := by unfold t; rw [← pow_two, inv_pow,Real.sq_sqrt hr'.le]
  have hs : (∑ i, (t • X i) * (t • X i)) ≤ 1 := by
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,he,←Finset.smul_sum]
    exact (smul_le_smul_of_nonneg_left (ha.trans ht) (inv_nonneg.mpr hr'.le)).trans_eq
      (inv_smul_smul₀ hr'.ne' _)
  have hq := p.bound _ (fun i => p.scale _ t (hX i) (by unfold t; positivity)) hs
  simp only [p.quad,pow_two,he,←Finset.mul_sum] at hq
  exact ((lt_div_iff₀ hb).mp hl).not_ge ((inv_mul_le_iff₀ hr').mp hq)

theorem convex (hb : 0 < b) (z : CMatrix m × ℝ) (hz : z ∈ convexHull ℝ (tests Q f)) :
    z.2 ≤ b * ‖z.1‖ := by
  obtain ⟨ι,inst,w,y,hw,_,hy,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose X hX ha hf using hy
  let T := fun i => Real.sqrt (w i) • X i
  have he (i) : T i * T i ≤ w i • (y i).1 := by
    unfold T
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,←pow_two,Real.sq_sqrt (hw i)]
    exact smul_le_smul_of_nonneg_left (ha i) (hw i)
  have hu (i) : f (T i) = w i * (y i).2 := by
    rw [hf]
    unfold T
    rw [p.quad,Real.sq_sqrt (hw i)]
  have ht := p.excess hb T (fun i => p.scale _ _ (hX i) (Real.sqrt_nonneg _))
    (Finset.sum_le_sum (fun i _ => he i))
  simpa only [Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,hu] using ht

end Family

theorem separate [NeZero m] (p : Family Q f b) (hb : 0 < b) :
    ∃ D : CMatrix m, 0 ≤ D ∧ (normalizedTrace D).re ≤ b ∧
      ∀ X, Q X → f X ≤ (normalizedTrace (D * (X * X))).re := by
  have ht (A : CMatrix m) (ha : 0 ≤ A) : (A,0) ∈ tests Q f :=
    ⟨0,p.origin,by simpa using ha,p.zero.symm⟩
  obtain ⟨g,hg,hz⟩ := majorize hb.le _ (ht _ le_rfl) (p.convex hb)
  obtain ⟨D,hd,he⟩ := positive g (fun X h => hz (X,0) (ht X h))
  refine ⟨D,hd,?_,?_⟩
  · have hu := he _ (IsStarProjection.one (R := CMatrix m)).isSelfAdjoint
    rw [mul_one] at hu
    rw [hu]
    exact (hg 1).trans (mul_le_of_le_one_right hb.le matrixOpNorm_one_le)
  · intro X hx
    have hX := (p.pos X hx).isSelfAdjoint
    rw [he _ (by change star (X * X) = X * X; rw [StarMul.star_mul,hX.star_eq])]
    exact hz (X * X,f X) ⟨X,hx,le_rfl,rfl⟩

end MIPStar.Connes.Charge
