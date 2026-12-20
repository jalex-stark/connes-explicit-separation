import Connes.Phase3Obstruction.EmberStart

/-! Apply Prism.central to the three pairs of shear generators,
using the rotation laws as in RayRows. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open AltPort Crown Heat Weighted Finset ConnesSeven
open Ray (Regular)
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Six d} {δ : ℝ} {x y : UnitaryMatrix d} {X : CMatrix d}

theorem oneCentral (h : Near (6*δ) (ck x (ck x y)) 1)
    (k : Near (6*δ) (ck y (ck x y)) 1) (hx : matrixOpNorm X ≤ 1) :
    disp (ck x y) X ^ 2 ≤ 369/100*(disp x X^2+disp y X^2) + 13536*δ^2 := by
  have a := (Near.ck_one.mp h.inv_first.swap.inv_first.swap).action hx
  have b := (Near.ck_one.mp k.inv_first.swap.inv_first.swap).action hx
  linarith only [Prism.central x y X,pow_le_pow_left₀ (hsNorm_nonneg _) a 2,
    pow_le_pow_left₀ (hsNorm_nonneg _) b 2]

theorem shears (g : Regular B δ) (hx : matrixOpNorm X ≤ 1) :
    24*cost B.shears X ≤
      838/100*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2)+40608*δ^2 := by
  have p := g.oa.pos
  have a : Near 0 (ad B.r B.t) B.u := .refl _
  have b : Near (2*(δ/8)) (ad B.r B.u) B.v := ad_twice g.cycle B.t
  have i : Near 0 (ad B.r⁻¹ B.t) B.v := .refl _
  have j : Near 0 (ad B.r⁻¹ B.u) B.t := by rw [Six.u, ad_cancel']; exact .refl _
  have m := a.comm b
  have o := i.comm j
  rw [← ad_ck] at m o
  have v : 9/2*δ ≤ 6*δ := by linarith only [p]
  have h := oneCentral (δ:=δ) (x:=B.t) (y:=B.u) (g.tp.mono v) (g.up.mono v) hx
  have t := oneCentral (δ:=δ) (x:=B.u) (y:=B.v)
    (((a.comm m).symm.trans (g.tp.conjugate_one B.r)).mono (by linarith only [p]))
    (((b.comm m).symm.trans (g.up.conjugate_one B.r)).mono (by linarith only [p])) hx
  have z := oneCentral (δ:=δ) (x:=B.v) (y:=B.t)
    (((i.comm o).symm.trans (g.tp.conjugate_one B.r⁻¹)).mono (by linarith only [p]))
    (((j.comm o).symm.trans (g.up.conjugate_one B.r⁻¹)).mono (by linarith only [p])) hx
  have l := cost_sum B.shears X
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,Nat.cast_ofNat] at l
  change disp B.t X ^ 2 + (disp (ck B.t B.u) X ^ 2 + (disp (ck B.u B.v) X ^ 2 +
    (disp B.u X ^ 2 + (disp B.v X ^ 2 + disp (ck B.v B.t) X ^ 2)))) =
      4 * 6 * cost B.shears X at l
  linarith only [h,t,z,l]

#print axioms shears
end MIPStar.Connes.Phase3Obstruction.Ember
