module

public import Connes.CrownBlockStep

@[expose] public section
/-! Relative smoothing. The first two heat distances leave room for
the tail of a geometric series in the bound with coefficient 1024. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis
noncomputable section
variable {d h l n : ℕ} {s e : ℝ} {X : CMatrix d}

theorem spare_aux {p v r y z g : ℝ}
    (hh : 0 ≤ y) (_hp : 0 ≤ p) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (f : 36*g = 20*y+r^2+z) (m : p ≤ 6*(20*y)) (a : v ≤ z) :
    46 * Real.sqrt p + 46 * Real.sqrt v + r ≤ 976 * Real.sqrt g := by
  have c := Real.sq_sqrt hg
  have hr : r ≤ 6*Real.sqrt g := by
    by_contra! h
    have q := pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ (0:ℕ))
    linarith only [c,f,q,a,hh,hv]
  have u : Real.sqrt p ≤ 15*Real.sqrt g :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [f,c,m,hh,a,hv,sq_nonneg r]⟩
  have w : Real.sqrt v ≤ 6*Real.sqrt g :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [f,c,hh,a,sq_nonneg r]⟩
  linarith only [u,w,hr,Real.sqrt_nonneg g]

theorem Base.spare (B : Base d) (X : CMatrix d) :
    46 * Real.sqrt (cost B.powers X) + 46 * Real.sqrt (cost B.shears X) + disp B.r X ≤
      976 * Real.sqrt (cost B.G X) := by
  have p := B.powers_le X
  rw [cost_sum] at p
  norm_num at p
  exact spare_aux (cost_pos _ _) (cost_pos _ _) (cost_pos _ _) (cost_pos _ _)
    (B.split_cost X) p (B.shears_le X)

/-- Costs for the middle and final points of one block. -/
theorem step_dists [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d) (V : Fin l → UnitaryMatrix d)
    (r : UnitaryMatrix d) (X : CMatrix d)
    (c : 46*Real.sqrt (cost U X) + 46*Real.sqrt (cost V X) + disp r X ≤ 976*e)
    (u : AtHeat U n s X) (v : AtHeat V n s X) :
    let Y := rotateMap r (heat V n X)
    hsNorm (X-Y) ≤ 976*e+s ∧ hsNorm (X-heat U n Y) ≤ 976*e+2*s := by
  let Y := rotateMap r (heat V n X)
  have p : hsNorm (X-Y) ≤ disp r X + hsNorm (X-heat V n X) := rotate_dist r _ _
  have m := (triangle X (heat U n X) (heat U n Y))
  rw [← map_sub] at m
  have h : hsNorm (heat U n (X-Y)) ≤ hsNorm (X-Y) :=
    matrixLazyMarkov_pow_hsNorm_le _ _ _
  exact ⟨by linarith only [p,c,v.1,Real.sqrt_nonneg (cost U X)],
    by linarith only [p,c,v.1,m,h,u.1]⟩

theorem initial_bound {U : Fin h → UnitaryMatrix d} {L : Fin 5 → UnitaryMatrix d}
    (k : ∀ X i, disp (L i) X ^ 2 ≤ 380 * cost U X) (u : AtHeat U n s X) (i : Fin 5) :
    disp (L i) (heat U n X) ≤ 20*s := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u.2 (by norm_num))
  apply (sq_le_sq₀ (disp_pos _ _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (cost_pos _ _)]
  linarith only [k (heat U n X) i,cost_pos U (heat U n X)]

#print axioms Base.spare
#print axioms step_dists

end
end MIPStar.Connes.Crown
