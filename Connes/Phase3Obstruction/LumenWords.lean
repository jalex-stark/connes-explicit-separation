import Connes.Phase3Obstruction.LumenTerminal

/-! Use the split-word estimates of HaloWords and LensWords at
the new focus weights and a directly measured one-percent tolerance. -/
namespace MIPStar.Connes.Phase3Obstruction.Lumen
open Lens AltPort Crown Weighted FiveSharp Matrix ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} [NeZero P.rank]
  {F : Matrix (Fin d) (Fin P.rank) ℂ} {B : Base d} {U : Six P.rank}
  {α β γ i j r : ℝ}

theorem nested (a : Match P F B.r U.r α (α^2)) (b : Match P F B.t U.t β (β^2))
    (p : 0 ≤ r) (h : 108*α^2 + β^2 ≤ 4*r^2)
    (hw : WeightedNear P (r/100*hsNorm P) (ck B.q B.p) B.u) :
    Near (9/2*(16/5*r)) (ck U.q U.p) U.u := by
  have hu := a.ad b
  have hv := a.inv.ad b
  have w := hw.left B.u⁻¹
  change WeightedNear P _ (B.u⁻¹ * ck (ck B.u B.v) (ck B.t B.u)) (B.u⁻¹ * B.u) at w
  rw [inv_mul_cancel,cancelWord,mul_assoc (ad B.v B.u⁻¹ * ck B.t B.u)] at w
  have m : (10*α+7*β)^2 ≤ 201*r^2 := by
    linarith only [h,sq_nonneg (756*α-10*β),sq_nonneg r]
  have n : (8*α+6*β)^2 ≤ 147*r^2 := by
    linarith only [h,sq_nonneg (648*α-8*β),sq_nonneg r]
  have d : 2*(8*α+6*β)*r ≤ 25*r^2 := by
    linarith only [n,sq_nonneg (8*α+6*β-12*r),sq_nonneg r]
  have q := ((hv.ad hu.inv).mul (b.ck hu)).join ((hv.ad hu).mul (b.ad hu.inv))
    (by positivity) (show 0 ≤ 9/2*(16/5*r) by positivity) w (by
      linarith only [h,m,n,d,sq_nonneg α,sq_nonneg r])
  change Near (9/2*(16/5*r)) ((ad U.v U.u⁻¹ * ck U.t U.u) * (ad U.v U.u * ad U.t U.u⁻¹)) 1 at q
  rw [← mul_assoc (ad U.v U.u⁻¹ * ck U.t U.u),←cancelWord] at q
  have a' := q.left U.u
  rw [mul_inv_cancel_left,mul_one] at a'
  exact a'


theorem power (a : Match P F x y (3/10*r) ((3/10*r)^2)) (p : 0 ≤ r)
    (u : WeightedNear P (r/100*hsNorm P) (x^19) 1) : Near (16/5*r) (y^19) 1 := by
  rw [show (19:ℕ) = 10+9 by decide,pow_add] at u ⊢
  apply (a.pow 10).join (a.pow 9) (by positivity) (by positivity) u
  push_cast
  linarith only [sq_nonneg r]

theorem cycle (a : Match P F x y (39/200*r) ((39/200*r)^2)) (p : 0 ≤ r)
    (u : WeightedNear P (r/100*hsNorm P) (x^3) 1) : Near ((16/5*r)/8) (y^3) 1 := by
  rw [show x^3 = x^2*x^1 from pow_add x 2 1] at u
  rw [show y^3 = y^2*y^1 from pow_add y 2 1]
  apply (a.pow 2).join (a.pow 1) (by positivity) (by positivity) u
  push_cast
  linarith only [sq_nonneg r]

variable {x z : UnitaryMatrix d} {y w : UnitaryMatrix P.rank} {k l : ℝ}

theorem central (a : Match P F x y α k) (b : Match P F z w β l)
    (hr : 0 ≤ r) (h : α+β ≤ 12*r) (hs : k+l ≤ 23*r^2)
    (u : WeightedNear P (r/100*hsNorm P) (ck x z) 1) : Near (9/2*(16/5*r)) (ck y w) 1 := by
  have v := pow_le_pow_left₀ (add_nonneg a.pos b.pos) h 2
  apply (a.mul b).join (b.mul a).inv (by positivity) (by positivity) u
  rw [show β+α = α+β by ring]
  linarith only [v,hs,mul_le_mul_of_nonneg_right h hr,sq_nonneg r]

theorem commutator (a : Match P F x y i k) (b : Match P F z w j l) (hr : 0 ≤ r)
    (hm : (i+j)^2 ≤ 113/100*r^2) (hk : k+l ≤ 26/100*r^2)
    (h : WeightedNear P (r/100*hsNorm P) (ck x z) 1) :
    Near (3/8*(16/5*r)) (ck y w) 1 := by
  apply (a.mul b).join (b.mul a).inv (by positivity) (by positivity) h
  linarith only [hm,hk,sq_nonneg (i+j-r),sq_nonneg r]

#print axioms nested
#print axioms commutator
end MIPStar.Connes.Phase3Obstruction.Lumen
