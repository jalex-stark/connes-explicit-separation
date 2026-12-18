module

public import Connes.HeatOrbit

@[expose] public section
/-! HEAT §3. Rotation permutes the five entries up to the cube and
the first two commutators. The exceptional shear has length eight
when measured against the Euclidean displacement. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown Weighted ConnesSeven Finset

variable {d : ℕ} {B : Six d} {X : CMatrix d} {δ : ℝ}

structure Moves (B : Six d) (δ : ℝ) : Prop where
  cycle : Near δ (B.r^3) 1
  ra : Near δ (ck B.r B.a) 1
  rb : Near δ (ck B.r B.b) 1
  ta : Near δ (ck B.t B.a) 1
  tb : Near δ (ck B.t B.b) 1
  tc : Near δ (ck B.t B.c) 1
  te : Near δ (ck B.t B.e) 1
  move : Near δ (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1))

theorem base_moves {A : Base d} (g : A.Inputs δ) : Moves (initial A) δ :=
  ⟨g.cycle,g.ra,g.rb,g.ta,g.tb,g.tc,g.te,g.move⟩

theorem six_moves (g : B.Strong δ) : Moves B δ :=
  ⟨g.cycle,g.ra,g.rb,g.ta,g.tb,g.tc,g.te,g.move⟩

def turn : Equiv.Perm (Fin 5) where
  toFun := ![0,1,3,4,2]
  invFun := ![0,1,4,2,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

namespace Moves
variable (g : Moves B δ)
include g

theorem permutes (i : Fin 5) : Near (2*δ) (ad B.r (B.H i)) (B.H (turn i)) := by
  have p := g.cycle.pos
  fin_cases i
  · exact (Near.ad_self.mpr (Near.ck_one.mp g.ra)).mono (by linarith)
  · exact (Near.ad_self.mpr (Near.ck_one.mp g.rb)).mono (by linarith)
  · exact (Near.refl B.d1).mono (by linarith)
  · exact ad_twice g.cycle B.c
  · change Near _ (ad B.r (ad B.r⁻¹ B.c)) B.c
    rw [ad_cancel]
    exact (Near.refl _).mono (by linarith)

theorem rotate (hx : matrixOpNorm X ≤ 1) :
    speed B.H (act B.r⁻¹ X) ≤ speed B.H X + 20*δ := by
  apply isometry turn g.cycle.pos
  intro i
  rw [disp_ad]
  linarith only [(g.permutes i).disp hx]

theorem back (hx : matrixOpNorm X ≤ 1) :
    speed B.H (act B.r X) ≤ speed B.H X + 20*δ := by
  apply isometry turn.symm g.cycle.pos
  intro i
  have h := g.permutes (turn.symm i)
  rw [Equiv.apply_symm_apply] at h
  have k := (Near.ad_inv.mp h).symm.disp hx
  rw [← inv_inv B.r,disp_ad]
  linarith only [k]

omit g in
theorem four_sum (B : Six d) (X : CMatrix d) :
    disp B.c X + disp B.a X + disp B.b X + disp B.d1 X ≤ 2*speed B.H X := by
  have t := speed_sq B.H X
  simp only [totalFive,Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero] at t
  change speed B.H X ^ 2 = disp B.a X^2 + (disp B.b X^2 +
    (disp B.c X^2 + (disp B.d1 X^2 + disp B.e X^2))) at t
  by_contra! bad
  have z := pow_lt_pow_left₀ bad (mul_nonneg (by norm_num) (speed_pos _ _))
    (by decide : 2 ≠ (0:ℕ))
  linarith only [z,t,sq_nonneg (disp B.e X),sq_nonneg (disp B.c X - disp B.a X),
    sq_nonneg (disp B.b X - disp B.d1 X),
    sq_nonneg (disp B.c X + disp B.a X - (disp B.b X + disp B.d1 X))]

#print axioms permutes
#print axioms four_sum
end Moves
end MIPStar.Connes.Heat
