import Connes.Phase3Small.FirstWave

/-! Link schedules for the second square. The fit certificate consists
only of inequalities between small natural numbers. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix Finset
open Double (Test)
open Win (sign colsign)
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

inductive Tier where | general | seven | eight deriving DecidableEq

def Tier.shift : Tier → ℕ | general => 30 | seven => 16 | eight => 12
def Tier.select : Tier → ℕ | general => 3 | seven => 3 | eight => 1
def Tier.change : Tier → ℕ | general => 27 | seven => 21 | eight => 13

def charge (r : p.Centers) (i j : J) : ℕ := if p.link (r.x i) (r.y j) then 2 else 6

def Fits (r : p.Centers) (τ : Tier) : Prop :=
  ∀ j : J, (∑ b, ∑ a, charge r a b) + charge r 0 j ≤ 2 * τ.shift ∧
    charge r 0 j ≤ 2 * τ.select ∧
    2 * (∑ i, charge r i j) + (∑ b, charge r 0 b) ≤ 2 * τ.change

instance (r : p.Centers) (τ : Tier) : Decidable (Fits r τ) := by unfold Fits; infer_instance

theorem always (r : p.Centers) : Fits r .general := by
  have top (i j : J) : charge r i j ≤ 6 := by unfold charge; split <;> decide
  intro j
  simp only [Tier.shift,Tier.select,Tier.change,Fin.sum_univ_three]
  refine ⟨?_,top 0 j,?_⟩ <;>
    linarith only [top 0 j,top 1 j,top 2 j,top 0 0,top 0 1,top 0 2,top 1 0,top 1 1,
      top 1 2,top 2 0,top 2 1,top 2 2]

noncomputable section
def Tier.ratio : Tier → ℝ | general => 1 | seven => 7/10 | eight => 1/2

theorem Tier.pos (τ : Tier) : 0 ≤ τ.ratio := by cases τ <;> norm_num [ratio]

theorem Tier.rate_ok (τ : Tier) (h : 0 ≤ δ) :
    drift (τ.shift * δ) (τ.select * δ) (τ.change * δ) + 3*(28*δ) ≤ 846*(τ.ratio*δ) ∧
    drift (τ.shift * δ) (τ.select * δ) (τ.change * δ) + 5*(28*δ) ≤ 902*(τ.ratio*δ) := by
  cases τ <;> constructor <;>
    norm_num [shift,select,change,ratio,drift,Gauge.cost] <;> linarith only [h]

namespace Aligned
variable (s : Aligned p c T δ) (r : p.Centers) {τ : Tier}

theorem support (i j : J) (b : Bool) :
    Square.Close (↑(charge r i j)*δ/2)
      (((s.square r).p i).pick (fun a => decide (sign a j = b))*T)
      (T*((s.square r).q j).pick (fun a => decide (colsign a j i = b))) := by
  rw [square,pick_obs,pick_obs,charge]
  split
  · rename_i h
    have z := s.single _ _ h b
    rw [r.rx,r.cy] at z
    apply Square.Close.mono z
    norm_num
  · have z := s.along _ _ (r.cells i j) b
    rw [r.rx,r.cy] at z
    apply Square.Close.mono z
    norm_num
    linarith

def gauge (f : Fits r τ) : Gauge (s.square r) (τ.shift * δ) (τ.select * δ) (τ.change * δ) where
  ρ i j := ↑(charge r i j)*δ
  a := mul_nonneg (Nat.cast_nonneg _) s.pos
  b := mul_nonneg (Nat.cast_nonneg _) s.pos
  c := mul_nonneg (Nat.cast_nonneg _) s.pos
  mate i j := from_pick _ i j (s.support r i j true)
  shift j := by
    have h : (∑ b, ∑ a, (charge r a b : ℝ)) + charge r 0 j ≤ 2 * (τ.shift : ℝ) := by
      exact_mod_cast (f j).1
    simp only [massCost,colCost,← Finset.sum_mul,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h s.pos
  keep j b := by
    have h : (charge r 0 j : ℝ) ≤ 2 * τ.select := by exact_mod_cast (f j).2.1
    exact (s.support r 0 j b).mono (by linarith only [mul_le_mul_of_nonneg_right h s.pos])
  fix j := by
    have h : 2 * (∑ i, (charge r i j : ℝ)) + (∑ b, (charge r 0 b : ℝ)) ≤ 2 * τ.change := by
      exact_mod_cast (f j).2.2
    simp only [colCost,rowCost,← Finset.sum_mul]
    linarith only [mul_le_mul_of_nonneg_right h s.pos]

#print axioms always
#print axioms Tier.rate_ok
#print axioms gauge
end Aligned
end
end MIPStar.Connes.Phase3Small
