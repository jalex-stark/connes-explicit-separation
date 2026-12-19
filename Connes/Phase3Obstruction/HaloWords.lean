import Connes.Phase3Obstruction.HaloProjection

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

theorem nested (a : Match P F B.r U.r α (α^2)) (b : Match P F B.t U.t β (β^2))
    (p : 0 ≤ r) (h : 48*α^2 + β^2 ≤ 4*r^2)
    (hw : WeightedNear P (r*hsNorm P) (ck B.q B.p) B.u) :
    Near (76/5*r) (ck U.q U.p) U.u := by
  have hu := a.ad b
  have hv := a.inv.ad b
  have w := hw.left B.u⁻¹
  change WeightedNear P _ (B.u⁻¹ * ck (ck B.u B.v) (ck B.t B.u)) (B.u⁻¹ * B.u) at w
  rw [inv_mul_cancel,cancelWord,mul_assoc (ad B.v B.u⁻¹ * ck B.t B.u)] at w
  have m : (10*α+7*β)^2 ≤ 205*r^2 := by
    linarith only [h,sq_nonneg (336*α-10*β),sq_nonneg r]
  have n : (8*α+6*β)^2 ≤ 150*r^2 := by
    linarith only [h,sq_nonneg (288*α-8*β),sq_nonneg r]
  have d : 2*(8*α+6*β)*r ≤ 25*r^2 := by
    linarith only [n,sq_nonneg (8*α+6*β-12*r),sq_nonneg r]
  have q := ((hv.ad hu.inv).mul (b.ck hu)).join ((hv.ad hu).mul (b.ad hu.inv))
    (by positivity) (show 0 ≤ 76/5*r by positivity) w (by
      linarith only [h,m,n,d,sq_nonneg α,sq_nonneg r])
  change Near (76/5*r) ((ad U.v U.u⁻¹ * ck U.t U.u) * (ad U.v U.u * ad U.t U.u⁻¹)) 1 at q
  rw [← mul_assoc,←cancelWord] at q
  have a' := q.left U.u
  rw [mul_inv_cancel_left,mul_one] at a'
  exact a'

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

theorem central (a : Match P F x y α k) (b : Match P F z w β l)
    (hr : 0 ≤ r) (h : α+β ≤ 12*r) (hs : k+l ≤ 23*r^2)
    (u : WeightedNear P (r*hsNorm P) (ConnesSeven.ck x z) 1) : Near (76/5*r) (ConnesSeven.ck y w) 1 := by
  have v := pow_le_pow_left₀ (add_nonneg a.pos b.pos) h 2
  apply (a.mul b).join (b.mul a).inv (by positivity) (by positivity) u
  rw [show β+α = α+β by ring]
  linarith only [v,hs,mul_le_mul_of_nonneg_right h hr,sq_nonneg r]

#print axioms nested
#print axioms exceptional
#print axioms power
#print axioms central
end MIPStar.Connes.Phase3Obstruction.Halo
