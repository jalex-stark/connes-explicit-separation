module

public import Connes.Charge.Cone
public import Connes.Moment.Basic
public import Connes.Remedy.Weak

/-! Specialization to families of positive half-rank tests in finite corners. -/

@[expose] public section
namespace MIPStar.Connes.Charge

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {m n h : ℕ} {E : Fin n → CMatrix m} {g b : ℝ} {v : Fin h → UnitaryMatrix m}

def Test (P X : CMatrix m) : Prop :=
  0 ≤ X ∧ P * X = X ∧ 2*X.rank ≤ P.rank

def Aggregate (E : Fin n → CMatrix m) (v : Fin h → UnitaryMatrix m) (g b : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (i : ι → Fin n) (X : ι → CMatrix m),
    (∀ j, Test (E (i j)) (X j)) → (∑ j, X j * X j) ≤ 1 →
    g * (∑ j, hsNorm (X j)^2) ≤ (∑ j, matrixCoordinateEnergy v (X j)) + b

noncomputable def value (v : Fin h → UnitaryMatrix m) (g : ℝ) (X : CMatrix m) :=
  g * hsNorm X ^ 2 - matrixCoordinateEnergy v X

theorem family [NeZero n] (a : Aggregate E v g b) :
    Family (fun X => ∃ i, Test (E i) X) (value v g) b := by
  constructor
  · exact ⟨0,le_rfl,mul_zero _,by simp⟩
  · rintro X ⟨i,hi⟩
    exact hi.1
  · rintro X t ⟨i,hx,he,hr⟩ ht
    refine ⟨i,smul_nonneg ht hx,by rw [mul_smul_comm,he],?_⟩
    have hh : (t • X).rank ≤ X.rank := by
      have h := Matrix.rank_mul_le_right (t • (1:CMatrix m)) X
      rwa [smul_mul_assoc,one_mul] at h
    exact (Nat.mul_le_mul_left _ hh).trans hr
  · intro X t
    rw [value,value,hsNorm_real_smul,Moment.energy_smul,mul_pow,sq_abs]
    ring
  · intro ι _ X hX hu
    choose i hi using hX
    have hh := a i X hi hu
    unfold value
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    exact sub_le_iff_le_add'.mpr hh

theorem uncapped [NeZero m] [NeZero n] (a : Aggregate E v g b) (hb : 0 < b) :
    ∃ D : CMatrix m, 0 ≤ D ∧ (normalizedTrace D).re ≤ b ∧
      ∀ i X, Test (E i) X → g * hsNorm X^2 ≤ matrixCoordinateEnergy v X +
        (normalizedTrace (D * (X * X))).re := by
  obtain ⟨D,hd,hm,h⟩ := separate (family a) hb
  exact ⟨D,hd,hm,fun i X hx => sub_le_iff_le_add'.mp (h X ⟨i,hx⟩)⟩

end MIPStar.Connes.Charge
