module

public import Connes.HeatJoint

@[expose] public section
/-! HEAT §4. Pair directly with the final positive form. Only the
other four generators need the mixed error term. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X : CMatrix d}

private theorem act_sq (x : UnitaryMatrix d) (X : CMatrix d) :
    disp x X ^ 2 = 2*((metric d).dot X X - (metric d).dot (act x X) X) := by
  rw [disp,← metric_self,Form.sub,Form.sub',Form.sub',act_dot,
    (metric d).flip X (act x X)]
  ring

theorem polar [NeZero d] [NeZero h] (x : UnitaryMatrix d) :
    let Y := heat U n X
    disp x Y ^ 2 ≤ disp x X ^ 2 + 2 * disp x X * length U n X +
      2*length U n X*(length U n (act x⁻¹ Y) + length U n Y) := by
  let Y := heat U n X
  let Q := act x⁻¹ Y
  have l := (cs U n X (Q-Y)).trans
    (mul_le_mul_of_nonneg_left (diff U n Q Y) (length_pos _ _ _))
  have m := (dot_cs (act x X-X) (X-Y)).trans
    (mul_le_mul_of_nonneg_left (dist U n X) (hsNorm_nonneg _))
  rw [Form.sub,Form.sub',Form.sub'] at l m
  change disp x Y ^ 2 ≤ disp x X ^ 2 + 2*disp x X*length U n X +
    2*length U n X*(length U n Q+length U n Y)
  rw [act_sq,act_sq,act_adj x Y Y]
  rw [act_adj x X Y] at m
  change _ ≤ disp x X * length U n X at m
  change ((metric d).dot X Q - (metric d).dot X Y) -
    ((metric d).dot Y Q - (metric d).dot Y Y) ≤ _ at l
  linarith only [l,m]

theorem mixed {a p b c e q : ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hq : 0 ≤ q)
    (h : a^2 ≤ p^2 + 2*p*b + 2*b*c) (u : p ≤ 100*q)
    (v : b ≤ toll e q) (w : c ≤ 28000*q) :
    a^2 ≤ 8800000*e*q + 240000000*q^2 := by
  unfold toll at v
  have j := mul_le_mul u v hb (by positivity)
  have k := mul_le_mul v w hc (by positivity)
  linarith only [h,j,k,pow_le_pow_left₀ hp u 2,sq_nonneg q,mul_nonneg he hq]

#print axioms polar
#print axioms mixed
end MIPStar.Connes.Heat
