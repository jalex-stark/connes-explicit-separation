module

public import Connes.CommonCut.Geometry

@[expose] public section
/-! Choose the projection by a single threshold after summing
the geometric penalty with a common marker. -/
namespace MIPStar.Connes.CommonCut
open ThomGame.Analysis
open Wide (outside outside_proj)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β ν η ρ : ℝ} {sch : Schedule γ β ν η ρ}

def bill (a : Route sch U n) (c : Channel U β) := (2^26:ℝ) • c.symm a.B

def due (a : Route sch U n) (c : Channel U β) (i : Fin n) := 1-c.symm (a.S i)+bill a c

structure First (a : Route sch U n) (c : Channel U β) where
  Q : Fin n → CMatrix d
  eq : ∀ i, Q i = Coinage.low (due a c i) w

def first (a : Route sch U n) (c : Channel U β) : First a c :=
  ⟨fun i => Coinage.low (due a c i) w,fun _ => rfl⟩

theorem bill_pos (a : Route sch U n) (c : Channel U β) : 0 ≤ bill a c :=
  smul_nonneg (by positivity) (c.symm_pos a.base)

theorem bill_cost (a : Route sch U n) (c : Channel U β) :
    (normalizedTrace (bill a c)).re ≤ 2^26*ρ := by
  rw [bill,normalizedTrace_real_smul,c.symm_trace]
  exact mul_le_mul_of_nonneg_left a.small (by positivity)

theorem due_pos (a : Route sch U n) (c : Channel U β) (i : Fin n) : 0 ≤ due a c i :=
  add_nonneg (sub_nonneg.mpr (c.symm_le_one (a.S_proj i).le_one)) (bill_pos a c)

namespace First

variable {a : Route sch U n} {c : Channel U β} (b : First a c)

theorem projQ (i : Fin n) : IsStarProjection (b.Q i) := by
  rw [b.eq i]
  exact Coinage.proj (due_pos a c i) _

theorem omitted {s : ℝ} (hl : s^2 = 2*γ) (i : Fin n) :
    w • (1-b.Q i) ≤ c.symm (1-matrixSpectralCut (a.D i) (s^2))+bill a c := by
  rw [b.eq i,map_sub,c.symm_one,hl]
  exact Coinage.missed (due_pos a c i) w_pos

theorem row [NeZero d] : ∑ i, b.Q i ≤ (9/16*γ⁻¹) • (1:CMatrix d) := by
  simp_rw [b.eq]
  have hg := sch.rad
  refine Coinage.rows (S:=fun i => c.symm (a.S i)) (r:=(2*γ)⁻¹)
    (fun i => c.symm_pos (a.S_proj i).nonneg)
    (fun i => c.symm_le_one (a.S_proj i).le_one) (bill_pos a c) (by norm_num [w])
    (by positivity) ?_ ?_
  · rw [mul_inv,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [w]) (inv_nonneg.mpr hg.le)
  have h := c.symm_mono a.S_sum
  rwa [map_sum,←Complex.coe_smul,map_smul,Complex.coe_smul,c.symm_one] at h

theorem leakB (i : Fin n) {Y : CMatrix d} (hy : 0 ≤ Y) (hle : Y ≤ b.Q i) :
    (normalizedTrace (a.B * c.symm Y)).re ≤ (1/2:ℝ)^36 * (normalizedTrace Y).re := by
  rw [b.eq] at hle
  have ht := Coinage.penalty (due_pos a c i) (le_add_of_nonneg_left
    (sub_nonneg.mpr (c.symm_le_one (a.S_proj i).le_one))) hy hle
  rw [bill,mul_smul_comm,normalizedTrace_real_smul,c.symm_flip] at ht
  unfold w at ht
  linarith only [ht]

theorem leakS (i : Fin n) {Y : CMatrix d} (hy : 0 ≤ Y) (hle : Y ≤ b.Q i) :
    (normalizedTrace ((1-a.S i)*c.symm Y)).re ≤ w * (normalizedTrace Y).re := by
  rw [b.eq] at hle
  rw [c.symm_flip,map_sub,c.symm_one]
  exact Coinage.penalty (due_pos a c i) (le_add_of_nonneg_right (bill_pos a c)) hy hle

theorem sharp_mass (i : Fin n) :
    (1-w)*(normalizedTrace (b.Q i)).re ≤ (normalizedTrace (a.F i)).re := by
  have hq := b.projQ i
  have ht := b.leakS i hq.nonneg le_rfl
  rw [sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re,c.symm_trace] at ht
  have h := normalizedTrace_mul_re_mono (a.S_proj i).nonneg (c.symm_le_one hq.le_one)
  rw [mul_one] at h
  linarith only [ht,h,a.S_mass i]

theorem massQ (i : Fin n) :
    (normalizedTrace (b.Q i)).re ≤ 33/32*(normalizedTrace (a.F i)).re := by
  have h := b.sharp_mass i
  unfold w at h
  linarith only [h,(Complex.nonneg_iff.mp (normalizedTrace_nonneg _ (a.proj i).nonneg)).1]

theorem total : (∑ i, (normalizedTrace (b.Q i)).re) ≤ 11/4 := by
  refine (Finset.sum_le_sum fun i _ => b.massQ i).trans ?_
  rw [←Finset.mul_sum]
  linarith only [a.mass]

theorem variance : (∑ i, c.variance (b.Q i)) ≤ 3 := by
  refine (Finset.sum_le_sum (g:=fun i => (normalizedTrace (b.Q i)).re) ?_).trans
    (b.total.trans (by norm_num))
  intro i _
  rw [Channel.variance,(b.projQ i).isIdempotentElem.eq]
  exact sub_le_self _ (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _
    (b.projQ i).nonneg (c.symm_pos (b.projQ i).nonneg))).1

theorem leakOutside (i : Fin n) {Y : CMatrix d} (hy : 0 ≤ Y) (hle : Y ≤ b.Q i) :
    (normalizedTrace (outside (Cover.state 0 a.F i)*c.symm Y)).re ≤
      (1/2:ℝ)^8 * (normalizedTrace Y).re := by
  have ht := normalizedTrace_mul_re_mono (c.symm_pos hy) (a.leakage i)
  rw [normalizedTrace_mul_comm (c.symm Y),mul_smul_comm,normalizedTrace_real_smul,
    mul_add,normalizedTrace_add,Complex.add_re,mul_smul_comm,mul_one,
    normalizedTrace_real_smul,c.symm_trace,normalizedTrace_mul_comm (c.symm Y)] at ht
  have hh := b.leakS i hy hle
  unfold w at hh
  linarith only [ht,hh]

end First
end
end MIPStar.Connes.CommonCut
