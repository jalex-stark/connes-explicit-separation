import Connes.CrownBlockStep

/-! Relative smoothing. The first two heat distances leave room for
the tail of a geometric series in the bound with coefficient 1024. -/
namespace MIPStar.Connes.Crown

open AltPort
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

#print axioms Base.spare

end
end MIPStar.Connes.Crown
