import Deprecated.Connes.Phase3Small.GrainLinks

namespace MIPStar.Connes.Phase3Small.Grain
open Square Matrix Finset
open Win (sign colsign)
open Double (Test)
open SwitchRow (row shift pick)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Frame} {c : Test}
    {s : Aligned w c T (88*δ)} (h : Profile s) (hd : 0 ≤ δ)
    (r : w.Centers) (f : Fits r)

def rate (i j : J) := 2*table i j

theorem bill : ∀ j : J, (∑ b, ∑ a, rate a b) + rate 0 j ≤ 1716 ∧ rate 0 j ≤ 66 ∧
    2 * (∑ i, rate i j) + (∑ b, rate 0 b) ≤ 2002 := by decide +kernel

include h hd f in
theorem support (i j : J) (b : Bool) :
    Square.Close (↑(rate i j)*δ/2)
      (((shift (s.square r)).p i).pick (fun a => decide (sign a j = b))*T)
      (T*((shift (s.square r)).q j).pick (fun a => decide (colsign a j i = b))) := by
  have t := along h hd _ _ _ _ _ (f i j) b
  rw [r.rx,r.cy] at t
  rw [shift,pick,Aligned.square,pick_obs,pick_obs]
  exact t.mono (by simp only [rate,Nat.cast_mul,Nat.cast_ofNat]; linarith)

def gauge : Gauge (shift (s.square r)) (858*δ) (33*δ) (1001*δ) where
  ρ i j := ↑(rate i j)*δ
  a := mul_nonneg (by norm_num) hd
  b := mul_nonneg (by norm_num) hd
  c := mul_nonneg (by norm_num) hd
  mate i j := from_pick _ i j (support h hd r f i j true)
  shift j := by
    have a : (∑ b, ∑ i, (rate i b : ℝ)) + rate 0 j ≤ 1716 := by exact_mod_cast (bill j).1
    simp only [massCost,colCost,← Finset.sum_mul,← add_mul,← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right a hd]
  keep j b := by
    have a : (rate 0 j : ℝ) ≤ 66 := by exact_mod_cast (bill j).2.1
    exact (support h hd r f 0 j b).mono (by linarith only [mul_le_mul_of_nonneg_right a hd])
  fix j := by
    have a : 2 * (∑ i, (rate i j : ℝ)) + (∑ b, (rate 0 b : ℝ)) ≤ 2002 := by
      exact_mod_cast (bill j).2.2
    simp only [colCost,rowCost,← Finset.sum_mul]
    linarith only [mul_le_mul_of_nonneg_right a hd]

#print axioms gauge
end
end MIPStar.Connes.Phase3Small.Grain
