import Deprecated.Connes.Phase3Obstruction.LensWords

/-! In the longest relation, use the cancellation from Short.
The two pieces contain 10 and 8 rotations, and 7 and 6 shears.
Keep the four displacement coordinates distinct for the other long
relation. -/
namespace MIPStar.Connes.Phase3Obstruction.Lens
open AltPort Crown Weighted FiveSharp Matrix ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} [NeZero P.rank]
  {F : Matrix (Fin d) (Fin P.rank) ℂ} {B : Base d} {U : Six P.rank}
  {α β γ i j r : ℝ}

theorem nested (a : Match P F B.r U.r α (α^2)) (b : Match P F B.t U.t β (β^2))
    (p : 0 ≤ r) (h : α^2 + β^2 ≤ r^2)
    (hw : WeightedNear P (r/100*hsNorm P) (ck B.q B.p) B.u) :
    Near (12*r) (ck U.q U.p) U.u := by
  have hu := a.ad b
  have hv := a.inv.ad b
  have w := hw.left B.u⁻¹
  change WeightedNear P _ (B.u⁻¹ * ck (ck B.u B.v) (ck B.t B.u)) (B.u⁻¹ * B.u) at w
  rw [inv_mul_cancel,cancelWord,mul_assoc (ad B.v B.u⁻¹ * ck B.t B.u)] at w
  have hx : α ≤ r := le_of_sq_le_sq (by linarith only [h,sq_nonneg β]) p
  have hy : β ≤ r := le_of_sq_le_sq (by linarith only [h,sq_nonneg α]) p
  have q := ((hv.ad hu.inv).mul (b.ck hu)).join ((hv.ad hu).mul (b.ad hu.inv))
    (by positivity) (show 0 ≤ 12*r by positivity) w (by
      linarith only [h,sq_nonneg (2*α-3*β),sq_nonneg α,sq_nonneg β,sq_nonneg r,
        mul_le_mul_of_nonneg_right hx p,mul_le_mul_of_nonneg_right hy p])
  change Near (12*r) ((ad U.v U.u⁻¹ * ck U.t U.u) * (ad U.v U.u * ad U.t U.u⁻¹)) 1 at q
  rw [← mul_assoc,←cancelWord] at q
  have a' := q.left U.u
  rw [mul_inv_cancel_left,mul_one] at a'
  exact a'

theorem exceptional (a : Match P F B.r U.r α (α^2)) (b : Match P F B.t U.t β (β^2))
    (c : Match P F B.c U.c γ (γ^2)) (m : Match P F B.a U.a i (i^2))
    (n : Match P F B.b U.b j (j^2)) (p : 0 ≤ r)
    (h : α^2 + β^2 + γ^2 + i^2 + j^2 ≤ r^2)
    (hw : WeightedNear P (r/100*hsNorm P) (ad B.t B.d1) (ck (ck B.c B.a) (ck B.b B.d1))) :
    Near (12*r) (ad U.t U.d1) (ck (ck U.c U.a) (ck U.b U.d1)) := by
  have t : (2*β+(2*α+γ))^2 ≤ 9*r^2 := by
    linarith only [h,sq_nonneg (α-β),sq_nonneg (α-2*γ),sq_nonneg (β-2*γ),
      sq_nonneg i,sq_nonneg j]
  have u : (8*α+8*γ+4*i+4*j)^2 ≤ 160*r^2 := by
    linarith only [h,sq_nonneg β,sq_nonneg (α-γ),sq_nonneg (α-2*i),sq_nonneg (α-2*j),
      sq_nonneg (γ-2*i),sq_nonneg (γ-2*j),sq_nonneg (i-j)]
  have d1 := a.ad c
  apply (b.ad d1).compare ((c.ck m).ck (n.ck d1)) (by positivity) (by positivity) hw
  linarith only [t,u,h,sq_nonneg r,sq_nonneg α,sq_nonneg β,sq_nonneg γ,sq_nonneg i,sq_nonneg j,
    sq_nonneg (r - (2*β+(2*α+γ)))]

#print axioms nested
#print axioms exceptional
end MIPStar.Connes.Phase3Obstruction.Lens
