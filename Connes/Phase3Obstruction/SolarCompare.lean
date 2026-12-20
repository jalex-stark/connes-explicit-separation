import Connes.Phase3Obstruction.SolarGap

/-! Track individual lamps through the conjugations in HingeSpin.
On each rotation only three of the five coordinates carry an error. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar
open AltPort Crown ConnesSeven Weighted Heat Hinge Finset Accel
variable {d : ℕ} {B : Base d} {X : CMatrix d} {a b c m e q : ℝ}
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

structure Five (B : Base d) (X : CMatrix d) (a b c m e : ℝ) : Prop where
  one : disp B.a X ≤ a
  two : disp B.b X ≤ b
  three : disp B.c X ≤ c
  four : disp B.d1 X ≤ m
  five : disp B.e X ≤ e

theorem Five.rotate (w : Five B X a b c m e) (g : Compared B X q) :
    Five B (act B.r⁻¹ X) (a+2*q) (b+2*q) m (e+2*q) c := by
  constructor <;> rw [disp_ad]
  · exact (g 0).trans (add_le_add w.one le_rfl)
  · exact (g 1).trans (add_le_add w.two le_rfl)
  · exact w.four
  · exact (g 2).trans (add_le_add w.five le_rfl)
  · rw [Base.e,ad_cancel];exact w.three

theorem Five.back (w : Five B X a b c m e) (g : Compared B X q) :
    Five B (act B.r X) (a+2*q) (b+2*q) e c (m+2*q) := by
  rw [← inv_inv B.r]
  constructor <;> rw [disp_ad]
  · exact (g 3).trans (add_le_add w.one le_rfl)
  · exact (g 4).trans (add_le_add w.two le_rfl)
  · exact w.five
  · rw [Base.d1,ad_cancel'];exact w.three
  · exact (g 5).trans (add_le_add w.four le_rfl)

theorem Five.tilt (w : Five B X a b c m e) (g : Compared B X q) :
    Five B (act B.t⁻¹ X) (a+2*q) (b+2*q) (c+2*q) (4*(a+b+c+m)+2*q) (e+2*q) := by
  constructor <;> rw [disp_ad]
  · exact (g 6).trans (add_le_add w.one le_rfl)
  · exact (g 7).trans (add_le_add w.two le_rfl)
  · exact (g 8).trans (add_le_add w.three le_rfl)
  · apply (g 10).trans
    change disp (ck (ck B.c B.a) (ck B.b B.d1)) X + 2*q ≤ _
    linarith only [disp_ck (ck B.c B.a) (ck B.b B.d1) X,disp_ck B.c B.a X,
      disp_ck B.b B.d1 X,w.one,w.two,w.three,w.four]
  · exact (g 9).trans (add_le_add w.five le_rfl)

theorem Five.right (w : Five B X a b c m e) (g : Compared B X q)
    (g' : Compared B (act B.r⁻¹ X) q) (g'' : Compared B (act B.t⁻¹ (act B.r⁻¹ X)) q) :
    Five B (act B.u⁻¹ X) (a+6*q) (b+6*q) (c+2*q) (m+2*q) (4*(a+b+m+e)+28*q) := by
  have l := ((w.rotate g).tilt g').back g''
  rw [Base.u,ad,mul_inv_rev,inv_inv,mul_inv_rev,act_mul,act_mul]
  exact ⟨l.one.trans_eq (by ring),l.two.trans_eq (by ring),l.three,l.four,l.five.trans_eq (by ring)⟩

theorem Five.left (w : Five B X a b c m e) (g : Compared B X q)
    (g' : Compared B (act B.r X) q) (g'' : Compared B (act B.t⁻¹ (act B.r X)) q) :
    Five B (act B.v⁻¹ X) (a+6*q) (b+6*q) (4*(a+b+e+c)+18*q) (m+6*q) (e+2*q) := by
  have l := ((w.back g).tilt g').rotate g''
  rw [Base.v,ad,mul_inv_rev,inv_inv,mul_inv_rev,inv_inv,act_mul,act_mul]
  exact ⟨l.one.trans_eq (by ring),l.two.trans_eq (by ring),l.three.trans_eq (by ring),
    l.four.trans_eq (by ring),l.five⟩

#print axioms Five.right
#print axioms Five.left
end MIPStar.Connes.Phase3Obstruction.Solar
