module

public import Connes.Accel.Six

@[expose] public section
/-! CASCADE §1. Joint control of the rotation, lamp and shear
costs. The factor 16 is larger than the square root of 7 times 36. -/
namespace MIPStar.Connes.Cascade

open ThomGame.Analysis Crown

theorem joint {p v r y z g : ℝ} (hh : 0 ≤ y) (hp : 0 ≤ p) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (f : 36*g = 20*y+r^2+z) (m : p ≤ 6*(20*y)) (a : v ≤ z) :
    30*Real.sqrt p + 30*Real.sqrt v + r ≤ 486*Real.sqrt g ∧
    Real.sqrt p + 30*Real.sqrt v + r ≤ 200*Real.sqrt g := by
  have c := Real.sq_sqrt hg
  have hr : r ≤ 6*Real.sqrt g := by
    by_contra! h
    have q := pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ (0:ℕ))
    linarith only [c,f,q,a,hh,hv]
  have t : Real.sqrt p + Real.sqrt v ≤ 16*Real.sqrt g := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [sq_nonneg (Real.sqrt p - 6*Real.sqrt v),Real.sq_sqrt hp,
      Real.sq_sqrt hv,c,f,m,a,sq_nonneg r,hg]
  have w : Real.sqrt v ≤ 6*Real.sqrt g :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [f,c,hh,a,sq_nonneg r]⟩
  constructor <;> linarith only [t,w,hr,Real.sqrt_nonneg g]

variable {d : ℕ}

theorem base (B : Base d) (X : CMatrix d) :
    30*Real.sqrt (cost B.powers X) + 30*Real.sqrt (cost B.shears X) + disp B.r X ≤
      486*Real.sqrt (cost B.G X) ∧
    Real.sqrt (cost B.powers X) + 30*Real.sqrt (cost B.shears X) + disp B.r X ≤
      200*Real.sqrt (cost B.G X) := by
  have p := B.powers_le X
  rw [cost_sum] at p
  norm_num at p
  exact joint (cost_pos _ _) (cost_pos _ _) (cost_pos _ _) (cost_pos _ _)
    (B.split_cost X) p (B.shears_le X)

theorem six (B : Weighted.Six d) (X : CMatrix d) :
    30*Real.sqrt (cost B.powers X) + 30*Real.sqrt (cost B.shears X) + disp B.r X ≤
      486*Real.sqrt (cost B.G X) ∧
    Real.sqrt (cost B.powers X) + 30*Real.sqrt (cost B.shears X) + disp B.r X ≤
      200*Real.sqrt (cost B.G X) := by
  have p := SixGap.powers_le B X
  rw [cost_sum] at p
  norm_num at p
  exact joint (cost_pos _ _) (cost_pos _ _) (cost_pos _ _) (cost_pos _ _)
    (SixGap.split_cost B X) p (SixGap.shears_le B X)

#print axioms base
#print axioms six
end MIPStar.Connes.Cascade
