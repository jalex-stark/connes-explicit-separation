module

public import Connes.CrownAngle

@[expose] public section
/-! SKEW §2. Charge less to the two generators which have
noncommuting relations with all the others. -/
namespace MIPStar.Connes.Skew

open Crown Grid

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {b : Form E}
    {P Q Z : E → E} (p : b.Projection P) (q : b.Projection Q)
    (z : b.Projection Z) (x : E)
    (hid : Q (P (Q x)) = (1/19 : ℝ) • (Q x - Z (Q x)))

include p q hid in
theorem dot_pq :
    b.dot (P (Q x)) (P (Q x)) =
      (1/19)*(b.dot (Q x) (Q x) - b.dot (Q x) (Z (Q x))) := by
  rw [p.energy, ← show b.dot (Q x) (Q (P (Q x))) = b.dot (Q x) (P (Q x))
      by rw [← q.adj, q.idem], hid, b.scale', b.sub']

include p q in
theorem form_lower (u v : ℝ) :
    0 ≤ b.dot x x + (u^2-2*u)*b.dot x (P x) + (v^2-2*v)*b.dot x (Q x) +
      2*u*v*b.dot (P x) (Q x) := by
  have h := b.pos (x - (u • P x + v • Q x))
  simp only [b.sub,b.sub',b.add,b.add',b.scale,b.scale',p.energy,q.energy,
    b.flip (P x) x,b.flip (Q x) x,b.flip (Q x) (P x)] at h
  linarith only [h]

include p q z hid in
theorem tilted :
    5/6 * b.dot x (x-P x) + 2/3 * b.dot x (x-Q x) ≤
      b.dot (x-P x+(x-Q x)) (x-P x+(x-Q x)) := by
  have h := dot_pq p q x hid
  rw [q.energy] at h
  have k := b.square (29/100) (P x) (P (Q x))
  rw [← p.adj (P x) (Q x), p.idem,p.energy] at k
  have a := form_lower p q x (76/100) (86/100)
  simp only [b.add,b.add',b.sub,b.sub',p.energy,q.energy,b.flip (P x) x,
    b.flip (Q x) x,b.flip (Q x) (P x)]
  linarith only [a,h,k,z.nonneg (Q x),p.nonneg x,q.nonneg x]

include p q hid in
theorem flat :
    63/64 * b.dot x (x-P x) + 63/64 * b.dot x (x-Q x) ≤
      b.dot (x-P x+(x-Q x)) (x-P x+(x-Q x)) +
        4 * (b.dot (Q x) (Q x) - b.dot (Q x) (Z (Q x))) := by
  have k := b.square (1/68) (P x) (P (Q x))
  rw [← p.adj (P x) (Q x), p.idem,p.energy] at k
  have h := dot_pq p q x hid
  simp only [b.add,b.add',b.sub,b.sub',p.energy,q.energy,b.flip (P x) x,
    b.flip (Q x) x,b.flip (Q x) (P x)]
  rw [q.energy] at h
  linarith only [form_lower p q x 1 1,h,k,b.pos (P (Q x)),p.nonneg x,q.nonneg x]

#print axioms tilted
#print axioms flat
end MIPStar.Connes.Skew
