module

public import Connes.Refine.Variance
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.GyzInterface

/-!
# Numerical conditions for repeated cuts

The first transition uses the variance of the supplied family. Later
transitions use the energy of the preceding family. Each transition
charges an overlap error ℓ on test projections. All these conditions
are inequalities between nonnegative real scalars.
-/

@[expose] public section
namespace MIPStar.Connes.Ramp

noncomputable section

def image (γ β : ℝ) := γ⁻¹ * (16/5*β^2)
def movement (γ β e : ℝ) := 2*1024^2*e + 2*(γ⁻¹*β)^2

def growth (j : ℕ) : ℝ := 1 + ((j:ℝ)+1)/128
def missing (j : ℕ) : ℝ := 35/4 + (j:ℝ)/64

end

structure Cut (γ β m ℓ e A : ℝ) : Prop where
  pos : 0 < m
  edge : m ≤ (1/2)^9
  penalty : 0 ≤ ℓ
  gentle : 4*m ≤ ℓ^2
  budget : 0 ≤ e
  coarea : ((2*image γ β+A)/m^2)*image γ β ≤ (e*m)^2

structure Start (γ β ν m ℓ e : ℝ) : Prop where
  cut : Cut γ β m ℓ e (2*ν)
  coverage : 11*ν ≤ (5/4*γ)^2*m

structure Advance (γ β e m ℓ u : ℝ) : Prop where
  cut : Cut γ β m ℓ u (movement γ β e)
  coverage : 16*movement γ β e ≤ (γ/64*m)^2

inductive Plan (γ β ν : ℝ) : ℕ → ℝ → ℝ → Prop
  | first {m ℓ e} (b : Start γ β ν m ℓ e) : Plan γ β ν 0 ℓ e
  | step {j a e m ℓ u} (p : Plan γ β ν j a e) (b : Advance γ β e m ℓ u) :
      Plan γ β ν (j+1) (a+ℓ) u

structure Finish (γ ε β : ℝ) (j : ℕ) (a e : ℝ) : Prop where
  short : j ≤ 7
  overlap : a ≤ 5/16
  budget : e ≤ ε/4
  mass : 2^28*ε ≤ γ/8
  discard : (64*(2+128*1025^2)+2*224^2*1025^2)*(γ⁻¹*β)^2 +
    2^88*image γ β ≤ (2^28*ε)/4

variable {γ β m ℓ e A : ℝ} {j : ℕ}

theorem Cut.level (b : Cut γ β m ℓ e A) : 0 < 1-2*m := by
  linarith only [b.edge]

theorem growth_pos (j : ℕ) : 0 < growth j := by unfold growth; positivity

theorem growth_bound (hj : j ≤ 7) : growth j ≤ 17/16 := by
  unfold growth
  linarith only [show (j:ℝ) ≤ 7 by exact_mod_cast hj]

theorem Cut.initial (b : Cut γ β m ℓ e A) : 1 ≤ (1-2*m) * growth 0 := by
  unfold growth
  norm_num
  linarith only [b.edge]

theorem Cut.later (b : Cut γ β m ℓ e A) (hj : j+1 ≤ 7) :
    growth j ≤ (1-2*m)*growth (j+1) := by
  have h := mul_le_mul_of_nonneg_right b.edge (growth_pos (j+1)).le
  unfold growth at h ⊢
  push_cast at h ⊢
  linarith only [h,show (j:ℝ)+1 ≤ 7 by exact_mod_cast hj]

end MIPStar.Connes.Ramp
