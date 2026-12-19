import Connes.Phase3Small.BranchResult

/-! Start the second lift at its most accessible row. Transposing two
row coordinates on the column measurements gives exactly the same
rectangles in the old answer labels. -/
namespace MIPStar.Connes.Phase3Small.SwitchRow
open Square Matrix Finset
open Double (Test Slot)
open Win (sign colsign)
open Duo (edge)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

def row := Equiv.swap (0:J) 1
def bitperm := Equiv.swap (1:I) 2

theorem double : ∀ i, row (row i) = i := by decide
theorem again : ∀ a, bitperm (bitperm a) = a := by decide
theorem side : ∀ i j b, colsign (bitperm b) j (row i) = colsign b j i := by decide +kernel

def shuffle (p : Obs d) : Obs d where
  P a := p.P (bitperm a)
  ok := ⟨fun i => p.ok.adj _,fun i => p.ok.idem _,
    fun i j h => p.ok.orth _ _ (bitperm.injective.ne h),
    (Equiv.sum_comp bitperm p.P).trans p.ok.total⟩

theorem pick (p : Obs d) (i j : J) (s : Bool) :
    (shuffle p).pick (fun a => decide (colsign a j i = s)) =
      p.pick (fun a => decide (colsign a j (row i) = s)) := by
  simp only [Obs.pick,Obs.eval,shuffle]
  rw [← Equiv.sum_comp bitperm (fun a => Square.bit (decide (colsign a j (row i) = s)) • p.P a)]
  simp only [side]

def shift (g : Snap T δ) : Snap T δ where
  p i := g.p (row i)
  q j := shuffle (g.q j)
  pos := g.pos
  link i j s := by rw [pick]; exact g.link _ _ _

theorem rectangle (g : Snap T δ) (i j : J) (a b : I) :
    ((shift g).p (row i)).P a * T * ((shift g).q j).P (bitperm b) =
      (g.p i).P a * T * (g.q j).P b := by
  simp only [shift,shuffle,double,again]

theorem cross {i j : J} {a b : I} (h : edge (i,a) (j,b)) :
    edge (row i,a) (j,bitperm b) := by
  change sign a j = colsign (bitperm b) j (row i)
  rw [side]
  exact h

def cost (r : p.Centers) (i j : J) := charge r (row i) j

def Fits (r : p.Centers) : Prop :=
  ∀ j : J, (∑ b, ∑ a, cost r a b) + cost r 0 j ≤ 28 ∧
    cost r 0 j ≤ 2 ∧ 2 * (∑ i, cost r i j) + (∑ b, cost r 0 b) ≤ 34

instance (r : p.Centers) : Decidable (Fits r) := by unfold Fits; infer_instance

variable (s : Aligned p c T δ) (r : p.Centers)
theorem support (i j : J) (b : Bool) :
    Square.Close (↑(cost r i j)*δ/2)
      (((shift (s.square r)).p i).pick (fun a => decide (sign a j = b))*T)
      (T*((shift (s.square r)).q j).pick (fun a => decide (colsign a j i = b))) := by
  rw [shift,pick]
  exact s.support r (row i) j b

def gauge (f : Fits r) : Gauge (shift (s.square r)) (14*δ) δ (17*δ) where
  ρ i j := ↑(cost r i j)*δ
  a := mul_nonneg (by norm_num) s.pos
  b := s.pos
  c := mul_nonneg (by norm_num) s.pos
  mate i j := from_pick _ i j (support s r i j true)
  shift j := by
    have h : (∑ b, ∑ a, (cost r a b : ℝ)) + cost r 0 j ≤ 28 := by exact_mod_cast (f j).1
    simp only [massCost,colCost,← Finset.sum_mul,← add_mul,← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right h s.pos]
  keep j b := by
    have h : (cost r 0 j : ℝ) ≤ 2 := by exact_mod_cast (f j).2.1
    exact (support s r 0 j b).mono (by linarith only [mul_le_mul_of_nonneg_right h s.pos])
  fix j := by
    have h : 2 * (∑ i, (cost r i j : ℝ)) + (∑ b, (cost r 0 b : ℝ)) ≤ 34 := by
      exact_mod_cast (f j).2.2
    simp only [colCost,rowCost,← Finset.sum_mul]
    linarith only [mul_le_mul_of_nonneg_right h s.pos]

#print axioms gauge
end
end MIPStar.Connes.Phase3Small.SwitchRow
