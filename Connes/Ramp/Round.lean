module

public import Connes.Ramp.Dual

/-! A common high threshold for the forward images. The preceding
projections are the reference family in the active coarea bound. -/

@[expose] public section
namespace MIPStar.Connes.Ramp

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β m ℓ e A : ℝ} {g : Dual U β} {P : Fin n → CMatrix d}

structure Round (g : Dual U β) (P : Fin n → CMatrix d) (m e : ℝ) where
  source : ∀ i, IsStarProjection (P i)
  edge : 0 < 1-2*m
  t : ℝ
  interval : t ∈ Set.Icc (1-2*m) (1-m)
  energy : (∑ i, matrixCoordinateEnergy U (matrixSpectralCut (g.up (P i)) t)) ≤ e

theorem choose [NeZero h] (g : Dual U β) (b : Cut γ β m ℓ e A) (hg : 0 < γ)
    (P : Fin n → CMatrix d) (hp : ∀ i, IsStarProjection (P i))
    (hs : (∑ i, P i) ≤ γ⁻¹ • (1 : CMatrix d))
    (hd : (∑ i, hsNorm (g.up (P i) - P i)^2) ≤ A) :
    Nonempty (Round g P m e) := by
  let Y := fun i => g.up (P i)
  have hm := b.pos
  have he := g.energy P hp hg hs
  obtain ⟨t,ht,hE⟩ := FineCut.choose_cut (a := 1-2*m) (b := 1-m) Y P
    (fun i => (g.up_pos (hp i).nonneg).isSelfAdjoint.isHermitian)
    hp U b.pos (by linarith only [b.edge]) le_rfl (by linarith only [hm])
  refine ⟨hp,b.level,t,ht,hE.trans ?_⟩
  rw [show 1-m-(1-2*m) = m by ring]
  apply (div_le_iff₀ hm).mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg b.budget hm.le,?_⟩
  have hb := div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) hd) (sq_nonneg m)
  have hu : 0 ≤ A := (Finset.sum_nonneg (fun i _ => sq_nonneg _)).trans hd
  have hi : 0 ≤ image γ β := (Finset.sum_nonneg (fun i _ => matrixCoordinateEnergy_nonneg _ _)).trans he
  exact (mul_le_mul hb he
    (Finset.sum_nonneg (fun i _ => matrixCoordinateEnergy_nonneg _ _))
    (by positivity)).trans b.coarea

namespace Round

variable (b : Round g P m e)

noncomputable abbrev Q (i : Fin n) := matrixSpectralCut (g.up (P i)) b.t

theorem proj (i : Fin n) : IsStarProjection (b.Q i) :=
  matrixSpectralCut_isStarProjection (g.up_pos (b.source i).nonneg).isSelfAdjoint.isHermitian _

theorem high (i : Fin n) : (1-2*m) • b.Q i ≤ g.up (P i) :=
  (smul_le_smul_of_nonneg_right b.interval.1 (b.proj i).nonneg).trans
    (Refine.cut_scale (g.up_pos (b.source i).nonneg) (b.edge.trans_le b.interval.1))

theorem mass (i : Fin n) : (1-2*m)*(normalizedTrace (b.Q i)).re ≤ (normalizedTrace (P i)).re := by
  have hi := normalizedTrace_re_mono (b.high i)
  rwa [normalizedTrace_real_smul,g.up_trace] at hi

theorem bound {M L : ℝ} (hs : (∑ i, P i) ≤ M • (1 : CMatrix d))
    (hm : M ≤ (1-2*m)*L) : (∑ i, b.Q i) ≤ L • (1 : CMatrix d) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => b.high i
  rw [← Finset.smul_sum, ← map_sum] at he
  have hl := he.trans (g.mono hs)
  rw [← Complex.coe_smul M,map_smul,Complex.coe_smul,g.up_one] at hl
  have hi := hl.trans (smul_le_smul_of_nonneg_right hm zero_le_one)
  rw [mul_smul] at hi
  have ht := smul_le_smul_of_nonneg_left hi (inv_nonneg.mpr b.edge.le)
  rwa [inv_smul_smul₀ b.edge.ne',inv_smul_smul₀ b.edge.ne'] at ht

noncomputable def pull (_ : Round g P m e) (i : Fin n) : CMatrix d →ₗ[ℂ] CMatrix d where
  toFun X := P i * g.down X * P i
  map_add' X Y := by rw [map_add,mul_add,add_mul]
  map_smul' r X := by rw [map_smul,mul_smul_comm,smul_mul_assoc]; rfl

theorem pull_eq (i : Fin n) (X : CMatrix d) : b.pull i X = P i * g.down X * P i := rfl

theorem pull_pos (i : Fin n) {X : CMatrix d} (hx : 0 ≤ X) : 0 ≤ b.pull i X :=
  FineCut.sandwich_pos (b.source i) (g.down_pos hx)

theorem pull_le (i : Fin n) {X : CMatrix d} (hx : X ≤ 1) : b.pull i X ≤ P i :=
  FineCut.sandwich_le (b.source i) (g.down_le hx)

theorem pull_trace (i : Fin n) {X : CMatrix d} (hx : 0 ≤ X) :
    (normalizedTrace (b.pull i X)).re ≤ (normalizedTrace X).re := by
  have ht := normalizedTrace_mul_re_mono (g.down_pos hx) (b.source i).le_one
  rw [mul_one,g.down_trace] at ht
  rw [pull_eq,normalizedTrace_mul_comm _ (P i),←mul_assoc,(b.source i).isIdempotentElem.eq,
    normalizedTrace_mul_comm (P i)]
  exact ht

end Round
end MIPStar.Connes.Ramp
