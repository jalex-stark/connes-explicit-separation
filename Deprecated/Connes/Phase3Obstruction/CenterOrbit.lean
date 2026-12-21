import Connes.Phase3Obstruction.CenterMotion
import Deprecated.Connes.Phase3Obstruction.ShortShears

/-! Rotate the exceptional shear as in HeatOrbit. The commutator
allowance now depends on the original power energy throughout. -/
namespace MIPStar.Connes.Phase3Obstruction.Variance
open AltPort Crown Crown.Grid Weighted Heat ConnesSeven Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d : ℕ} [NeZero d] {B : Six d} {X Z : CMatrix d} {δ q : ℝ}

omit [NeZero d] in
theorem shear (g : Moves B δ) (hz : matrixOpNorm Z ≤ 1)
    (hd : 2048*δ ≤ q) (hs : speed B.H Z ≤ 95*q)
    (m : Motion B Z (60*cost B.powers X + 130000000*δ^2))
    (he : cost B.powers X ≤ 201*q^2) :
    speed B.H (act B.t⁻¹ Z) ≤ 327*q := by
  have hp := g.cycle.pos
  have hq : 0 ≤ q := by linarith only [hd,hp]
  have u : disp (ck (ck B.c B.a) (ck B.b B.d1)) Z ≤ 312*q := by
    unfold Motion at m
    apply (sq_le_sq₀ (disp_pos _ _) (by positivity)).mp
    linarith only [m,he,pow_le_pow_left₀ (show 0 ≤ 2048*δ by positivity) hd 2,
      pow_le_pow_left₀ (disp_pos _ _) (disp_ck (ck B.c B.a) (ck B.b B.d1) Z) 2,
      sq_nonneg (disp (ck B.c B.a) Z - disp (ck B.b B.d1) Z),sq_nonneg q]
  have e : disp (B.H 3) (act B.t⁻¹ Z) ≤ 625/2*q := by
    rw [disp_ad]
    change disp (ad B.t B.d1) Z ≤ _
    linarith only [g.move.disp hz,u,hd,hq]
  have j (i : Fin 5) (hi : i ≠ 3) : disp (B.H i) (act B.t⁻¹ Z) ≤ disp (B.H i) Z+2*δ := by
    rw [disp_ad]
    have h : Near δ (ck B.t (B.H i)) 1 := by
      fin_cases i
      · exact g.ta
      · exact g.tb
      · exact g.tc
      · exact (hi rfl).elim
      · exact g.te
    exact (Near.ad_self.mpr (Near.ck_one.mp h)).disp hz
  have a := charge (L:=B.H) (Y:=Z) (Z:=act B.t⁻¹ Z) (Equiv.refl _) (δ:=2*δ) (by positivity)
    (fun i => if i = 3 then (625/2*q)^2 else 0) (by
      intro i
      dsimp only
      by_cases b : i = 3
      · subst i
        rw [if_pos rfl]
        exact (pow_le_pow_left₀ (disp_pos _ _) e 2).trans (le_add_of_nonneg_left (sq_nonneg _))
      rw [if_neg b,add_zero]
      exact pow_le_pow_left₀ (disp_pos _ _) (j i b) 2)
  simp only [sum_ite_eq',mem_univ,if_true] at a
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  rw [speed_sq]
  linarith only [a,speed_sq B.H Z,pow_le_pow_left₀ (speed_pos _ _) hs 2,
    mul_le_mul hs hd (by positivity) (by positivity),
    pow_le_pow_left₀ (show 0 ≤ 2048*δ by positivity) hd 2,sq_nonneg q]

theorem orbit (g : Moves B δ) (p : Bridges B δ) (hx : matrixOpNorm X ≤ 1)
    (hd : 2048*δ ≤ q) (hs : speed B.H X ≤ 94*q)
    (he : cost B.powers X ≤ 201*q^2) (i : Fin 4) :
    speed B.H (act (B.G (Fin.natAdd 5 i))⁻¹ X) ≤ 328*q := by
  have h := g.cycle.pos
  have hq : 0 ≤ q := by linarith only [hd,h]
  have m (x : UnitaryMatrix d) (Y : CMatrix d) (hy : matrixOpNorm Y ≤ 1) :
      matrixOpNorm (act x Y) ≤ 1 := (act_op _ _).le.trans hy
  fin_cases i
  · exact (g.rotate hx).trans (by linarith)
  · exact (shear g hx hd (by linarith) (direct p hx h) he).trans (by linarith)
  · change speed B.H (act (ad B.r B.t)⁻¹ X) ≤ _
    rw [ad,mul_inv_rev,inv_inv,mul_inv_rev,act_mul,act_mul]
    have u := m B.r⁻¹ X hx
    have v := m B.t⁻¹ _ u
    have a := rotate p hx B.r turn g.permutes
    have b := shear g u hd (by linarith only [g.rotate hx,hs,hd,hq]) a he
    linarith only [g.back v,b,hd,hq]
  · change speed B.H (act (ad B.r⁻¹ B.t)⁻¹ X) ≤ _
    rw [ad,mul_inv_rev,inv_inv,mul_inv_rev,inv_inv,act_mul,act_mul]
    have u := m B.r X hx
    have v := m B.t⁻¹ _ u
    have a := rotate p hx B.r⁻¹ turn.symm (by
      intro i
      have t := g.permutes (turn.symm i)
      rw [Equiv.apply_symm_apply] at t
      exact (Near.ad_inv.mp t).symm)
    rw [inv_inv] at a
    have b := shear g u hd (by linarith only [g.back hx,hs,hd,hq]) a he
    linarith only [g.rotate v,b,hd,hq]

#print axioms orbit
end MIPStar.Connes.Phase3Obstruction.Variance
