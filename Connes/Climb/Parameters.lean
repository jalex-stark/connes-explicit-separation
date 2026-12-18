module

public import Connes.Pulse.Family
public import Connes.Radius.Coverage
public import Connes.Ramp.Stage
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.FineCut.Coarea
public import Connes.GyzInterface
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round

/-! A step separates the movement estimate used for coverage from
the new active-mass estimate used for the energy budget. -/

@[expose] public section
namespace MIPStar.Connes.Climb

open ThomGame.Analysis Ramp

noncomputable def row (γ : ℝ) := (3/5)*γ⁻¹
noncomputable def imageBound (γ β : ℝ) := row γ * (16/5*β^2)

structure Step (γ β e m l u : ℝ) : Prop where
  pos : 0 < m
  edge : m ≤ (1/2)^9
  amp : 0 < l
  gentle : 2*m ≤ l^2
  next : 0 ≤ u
  coverage : 16*movement γ β e ≤ (γ/64*m)^2
  spectral : Pulse.activeBudget e (imageBound γ β) (row γ*β) / m * imageBound γ β ≤ (u*m)^2

variable {γ β e m l u : ℝ} {j : ℕ}

theorem Step.later (z : Step γ β e m l u) (hj : j+1 ≤ 7) :
    growth j ≤ (1-2*m)*growth (j+1) := by
  have h := mul_le_mul_of_nonneg_right z.edge (growth_pos (j+1)).le
  unfold growth at h ⊢
  push_cast at h ⊢
  linarith only [h,show (j:ℝ)+1 ≤ 7 by exact_mod_cast hj]

end MIPStar.Connes.Climb
