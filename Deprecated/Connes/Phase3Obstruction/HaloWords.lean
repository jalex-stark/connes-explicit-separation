import Connes.Phase3Obstruction.HaloWords
import Deprecated.Connes.Phase3Obstruction.HaloProjection

/-! Declarations formerly in `Connes.Phase3Obstruction.HaloWords` that no main theorem uses. -/

/-! In the longest relation, use the cancellation from Short.
The two pieces contain 10 and 8 rotations, and 7 and 6 shears.
Keep the four displacement coordinates distinct for the other long
relation. -/
namespace MIPStar.Connes.Phase3Obstruction.Halo
open Lens AltPort Crown Weighted FiveSharp Matrix ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} [NeZero P.rank]
  {F : Matrix (Fin d) (Fin P.rank) ℂ} {B : Base d} {U : Six P.rank}
  {α β γ i j r : ℝ}

theorem exceptional (a : Match P F B.r U.r α (α^2)) (b : Match P F B.t U.t β (β^2))
    (c : Match P F B.c U.c γ (γ^2)) (m : Match P F B.a U.a i (i^2))
    (n : Match P F B.b U.b j (j^2)) (p : 0 ≤ r)
    (h : 48*α^2 + β^2 ≤ 4*r^2) (v : γ^2 + i^2 + j^2 ≤ 5/4*r^2)
    (hw : WeightedNear P (r*hsNorm P) (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1))) :
    Near (76/5*r) (ad U.t U.d1) (ck (ck U.c U.a) (ck U.b U.d1)) := by
  have t : (2*β+(2*α+γ))^2 ≤ 36*r^2 := by
    have z : 2*β+(2*α+γ) ≤ 6*r := by
      have e : β ≤ 2*r := le_of_sq_le_sq (by linarith only [h,sq_nonneg α]) (by positivity)
      have w : α ≤ 3/10*r := le_of_sq_le_sq (by linarith only [h,sq_nonneg β,sq_nonneg r]) (by positivity)
      have y : γ ≤ 9/8*r := le_of_sq_le_sq
        (by linarith only [v,sq_nonneg i,sq_nonneg j,sq_nonneg r]) (by positivity)
      linarith only [p,e,w,y]
    have hp := a.pos
    have hb := b.pos
    have hc := c.pos
    linarith only [pow_le_pow_left₀ (by positivity) z 2]
  have u : (8*α+8*γ+4*i+4*j)^2 ≤ 180*r^2 := by
    have y : (8*γ+4*i+4*j)^2 ≤ 120*r^2 := by
      linarith only [v,sq_nonneg (γ-2*i),sq_nonneg (γ-2*j),sq_nonneg (i-j)]
    linarith only [y,h,sq_nonneg β,sq_nonneg (32*α-(8*γ+4*i+4*j)),sq_nonneg r]
  have d1 := a.ad c
  apply (b.ad d1).compare ((c.ck m).ck (n.ck d1)) (by positivity) (by positivity) hw
  linarith only [t,u,h,v,sq_nonneg r,sq_nonneg i,sq_nonneg j,sq_nonneg α,
    sq_nonneg (r-(2*β+(2*α+γ)))]

variable {x z : UnitaryMatrix d} {y w : UnitaryMatrix P.rank} {k l : ℝ}

theorem power (a : Match P F x y (9/8*r) ((9/8*r)^2)) (p : 0 ≤ r)
    (u : WeightedNear P (r*hsNorm P) (x^19) 1) : Near (76/5*r) (y^19) 1 := by
  rw [show (19:ℕ) = 10+9 by decide,pow_add] at u ⊢
  apply (a.pow 10).join (a.pow 9) p (by positivity) u
  push_cast
  linarith only [sq_nonneg r]

#print axioms exceptional
#print axioms power
end MIPStar.Connes.Phase3Obstruction.Halo
