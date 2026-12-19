import Connes.Phase3Obstruction.FareArcs

/-! The change of representatives is already paid at each end.
As in Arcs, average the square over k before averaging over n. -/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open AltPort Crown Crown.Grid FiveSharp Weighted Finset
open Skew (account spread)
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {x y : UnitaryMatrix d}

open Oriented (slope arcSq)

def copyX (n j : F) : ℝ := roll j * arc n + 15700
def copyY (n : F) : ℝ := 4590 * arc n + 15700
def copyCost (n j k : F) : ℝ := copyX n j + Model.delta n j k

theorem copyBounds (p : Model.Replica D ε x y) (dx : disp x D ≤ 7*ε) (dy : disp y D ≤ 7*ε) (n i j k : F) :
    WeightedNear D (copyCost n j k*ε) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (copyY n*ε) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) ∧
    WeightedNear D (copyCost n j (k+n*j)*ε) (section19 x y i j k*(x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (copyY n*ε) (section19 x y i j k*(y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have pos : 0 ≤ ε := by linarith only [dx,disp_pos x D]
  have u := copyForward p dx dy n i j k
  have a := (copyForward p dx dy n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have b := (copyForward p dx dy n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at a
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at b
  unfold copyCost copyX copyY
  exact ⟨u.1.mono (by linarith only [pos]),u.2.mono (by linarith only [pos]),
    a.mono (by linarith only [pos,disp_digit dx n]),
    b.mono (by linarith only [pos,disp_digit dy n])⟩

theorem deltaSq (n j : F) : avg (fun k => Model.delta n j k ^ 2) ≤ 254^2*120*slope j^2 := by
  have m (k : F) : Model.delta n j k ^ 2 = 254^2*Oriented.signDiff n j k^2 := by
    unfold Model.delta Oriented.signDiff
    split <;> ring
  simp only [m,avg_mul]
  linarith only [Oriented.delta2 n j]

theorem costMean (n j : F) :
    avg (fun k => copyCost n j k ^ 2) ≤ copyX n j ^ 2 + 254^2*120*slope j^2 := by
  have e (k : F) : copyCost n j k^2 = copyX n j^2 + 2*copyX n j*Model.delta n j k + Model.delta n j k^2 := by
    unfold copyCost; ring
  simp only [e,avg_add,avg_mul,avg_const,Model.deltaMean,mul_zero,add_zero]
  exact add_le_add le_rfl (deltaSq n j)

def polynomial (j : F) :=
  30*roll j^2 + 2*roll j*15700*(90/19) + 15700^2 + 254^2*120*slope j^2 +
    (30*4590^2+2*4590*15700*(90/19)+15700^2)

theorem arcMean (j : F) :
    avg (fun n => (copyX n j ^ 2 + 254^2*120*slope j^2) + copyY n ^ 2) = polynomial j := by
  unfold copyX copyY
  rw [avg_add,avg_add,arcSq,arcSq,avg_const]
  rfl

theorem exactMean : avg polynomial ≤ 13302000000 := by
  have a : ∑ i : F, (i.val:ℝ) = 171 := by norm_cast
  have b : ∑ i : F, (i.val:ℝ)^2 = 2109 := by norm_cast
  have c : ∑ i : F, (i.val:ℝ)^3 = 29241 := by norm_cast
  have d : ∑ i : F, (i.val:ℝ)^4 = 432345 := by norm_cast
  have e (i : F) : polynomial i =
    (8177403/10)* (i.val:ℝ)^4 + (-155370657/5)* (i.val:ℝ)^3 + (1560573892689/7220)* (i.val:ℝ)^2 + (570800780037/380)* (i.val:ℝ)^1 + 15217175287697/3040 := by
    unfold polynomial roll Oriented.rate Oriented.slope
    ring
  simp only [Crown.Grid.avg_eq,e,pow_one,sum_add_distrib,←mul_sum,a,b,c,d,
    sum_const,card_univ,show Fintype.card F=19 by decide,nsmul_eq_mul]
  norm_num

#print axioms exactMean
end
end MIPStar.Connes.Phase3Obstruction.Fare
