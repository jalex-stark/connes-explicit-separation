import Connes.Phase3Small.BeamProfile

/-! Reorder the inner rows as one, two, zero. The relabeling of
the right answer depends on the column parity. -/
namespace MIPStar.Connes.Phase3Small.Beam
open Square Matrix Finset
open Win (sign colsign)
open Double (Test)
open Duo (edge)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Frame} {c : Test}

def row : Equiv.Perm J where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide
  right_inv := by decide

def labels (j : J) : Equiv.Perm I where
  toFun := if j=2 then ![1,2,0,3] else ![0,3,1,2]
  invFun := if j=2 then ![2,0,1,3] else ![0,2,3,1]
  left_inv := by fin_cases j <;> decide
  right_inv := by fin_cases j <;> decide

theorem side : ∀ i j b, colsign (labels j b) j i = colsign b j (row.symm i) := by decide +kernel

theorem pick (p : Obs d) (i j : J) (b : Bool) :
    (rename p (labels j)).pick (fun a => decide (colsign a j i = b)) =
      p.pick (fun a => decide (colsign a j (row.symm i) = b)) := by
  rw [ren_pick]
  simp only [side]

def shift (g : Snap T δ) : Snap T δ where
  p i := g.p (row.symm i)
  q j := rename (g.q j) (labels j)
  pos := g.pos
  link i j s := by rw [pick]; exact g.link _ _ _

theorem rectangle (g : Snap T δ) (i j : J) (a b : I) :
    ((shift g).p (row i)).P a * T * ((shift g).q j).P (labels j b) =
      (g.p i).P a * T * (g.q j).P b := by
  simp only [shift,rename,Equiv.symm_apply_apply]

theorem cross {i j : J} {a b : I} (h : edge (i,a) (j,b)) :
    edge (row i,a) (j,labels j b) := by
  change sign a j = colsign (labels j b) j (row i)
  rw [side,Equiv.symm_apply_apply]
  exact h

def central (i j : J) := table (SwitchRow.row i) j
def rate (i j : J) := 2*central (row.symm i) j

theorem bill : ∀ j : J, (∑ b, ∑ a, rate a b) + rate 0 j ≤ 1276 ∧ rate 0 j ≤ 34 ∧
    2 * (∑ i, rate i j) + (∑ b, rate 0 b) ≤ 1618 := by decide +kernel

variable {s : Aligned w c T (88*δ)} (h : Profile s) (hd : 0 ≤ δ) (r : w.Centers) (f : Fits r)

include h hd f in
theorem step (i j : J) (b : Bool) :
    Square.Close ((central i j : ℝ)*δ)
      ((Double.cut (s.p (r.x i)) (Double.bitA j)).P b*T)
      (T*(Double.cut (s.q (r.y j)) (Double.bitB j i)).P b) := by
  have a := along h hd _ _ _ _ _ (f (SwitchRow.row i) j) b
  rw [SwitchRow.double,r.rx,r.cy] at a
  exact a

include h hd f in
theorem support (i j : J) (b : Bool) :
    Square.Close (↑(rate i j)*δ/2)
      (((shift (s.square r)).p i).pick (fun a => decide (sign a j = b))*T)
      (T*((shift (s.square r)).q j).pick (fun a => decide (colsign a j i = b))) := by
  have t := step h hd r f (row.symm i) j b
  rw [shift,pick,Aligned.square,pick_obs,pick_obs]
  exact t.mono (by simp only [rate,Nat.cast_mul,Nat.cast_ofNat]; linarith)
def inner : Gauge (shift (s.square r)) (638*δ) (17*δ) (809*δ) where
  ρ i j := ↑(rate i j)*δ
  a := mul_nonneg (by norm_num) hd
  b := mul_nonneg (by norm_num) hd
  c := mul_nonneg (by norm_num) hd
  mate i j := from_pick _ i j (support h hd r f i j true)
  shift j := by
    have a : (∑ b, ∑ i, (rate i b : ℝ)) + rate 0 j ≤ 1276 := by exact_mod_cast (bill j).1
    simp only [massCost,colCost,← Finset.sum_mul,← add_mul,← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right a hd]
  keep j b := by
    have a : (rate 0 j : ℝ) ≤ 34 := by exact_mod_cast (bill j).2.1
    exact (support h hd r f 0 j b).mono (by linarith only [mul_le_mul_of_nonneg_right a hd])
  fix j := by
    have a : 2 * (∑ i, (rate i j : ℝ)) + (∑ b, (rate 0 b : ℝ)) ≤ 1618 := by
      exact_mod_cast (bill j).2.2
    simp only [colCost,rowCost,← Finset.sum_mul]
    linarith only [mul_le_mul_of_nonneg_right a hd]

#print axioms inner
end
end MIPStar.Connes.Phase3Small.Beam
