module

public import Connes.HingeRoot
public import Connes.CascadeBudget

@[expose] public section
/-! HINGE §4. The two initial paths control the distance to the
whole averaged matrix and the seminorm at the middle point. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Heat Weighted
variable {d n : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q : ℝ}

noncomputable def limit (e q : ℝ) := 246*e+20480*q

theorem reach (u : Contract B.powers n q Z) (v : Contract B.shears n q Z) :
    hsNorm (Z-Weighted.block B n Z) ≤ limit (Real.sqrt (cost B.G Z)) q ∧
    length B.powers n (mid B n Z) ≤ limit (Real.sqrt (cost B.G Z)) q := by
  let X := mid B n Z
  have z : disp B.r Z ≤ 6*Real.sqrt (cost B.G Z) :=
    disp_le_sqrt B.G Z 5 (k:=6) (by norm_num) (by norm_num)
  have r : hsNorm (Z-X) ≤ disp B.r Z + length B.shears n Z :=
    (rotate_dist _ _ _).trans (add_le_add le_rfl (dist _ _ _))
  have b : length B.powers n Z + hsNorm (Z-X) ≤ limit (Real.sqrt (cost B.G Z)) q := by
    unfold limit
    linarith only [z,r,(Cascade.base B Z).1,u.travel,v.travel]
  refine ⟨?_,(move B.powers n X Z).trans b⟩
  have t := triangle Z (heat B.powers n Z) (heat B.powers n X)
  rw [← map_sub] at t
  exact t.trans ((add_le_add (dist _ _ _) (matrixLazyMarkov_pow_hsNorm_le _ _ _)).trans b)

theorem scalar {a p b c e q : ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hq : 0 ≤ q)
    (h : a^2 ≤ p^2 + 2*p*b + 2*b*c) (u : p ≤ 153*q)
    (v : b ≤ limit e q) (w : c ≤ 105000*q) :
    a^2 ≤ 52000000*e*q + 4400000000*q^2 := by
  unfold limit at v
  have j := mul_le_mul u v hb (by positivity)
  have k := mul_le_mul v w hc (by positivity)
  linarith only [h,j,k,pow_le_pow_left₀ hp u 2,sq_nonneg q,mul_nonneg he hq]

#print axioms reach
#print axioms scalar
end MIPStar.Connes.Hinge
