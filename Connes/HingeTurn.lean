module

public import Connes.HeatShear
public import Connes.Accel.Controls

@[expose] public section
/-! HINGE §3. Movement of the five generators from local comparisons
only, including a comparison for the one exceptional coordinate. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Heat Weighted ConnesSeven Finset
variable {d : ℕ} {B : Base d} {X : CMatrix d} {e : ℝ}

theorem rotate_bound (f : Equiv.Perm (Fin 5)) (he : 0 ≤ e) {Y : CMatrix d}
    (h : ∀ i, disp (B.H i) Y ≤ disp (B.H (f i)) X + 2*e) :
    speed B.H Y ≤ speed B.H X + 10*e := by
  have a := Heat.charge (L:=B.H) (Y:=X) (Z:=Y) f (δ:=2*e) (by positivity)
    (fun _ => 0) (fun i => (pow_le_pow_left₀ (disp_pos _ _) (h i) 2).trans_eq (add_zero _).symm)
  rw [sum_const_zero] at a
  apply (sq_le_sq₀ (speed_pos _ _) (add_nonneg (speed_pos _ _) (by positivity))).mp
  linarith only [a,speed_sq B.H X,speed_sq B.H Y,sq_nonneg e]

theorem rotate (g : Compared B X e) (he : 0 ≤ e) :
    speed B.H (act B.r⁻¹ X) ≤ speed B.H X + 10*e := by
  apply rotate_bound turn he
  intro j
  rw [disp_ad]
  fin_cases j
  · exact g 0
  · exact g 1
  · exact le_add_of_nonneg_right (by positivity)
  · exact g 2
  · change disp (ad B.r (ad B.r⁻¹ B.c)) X ≤ disp B.c X + _
    rw [ad_cancel]
    exact le_add_of_nonneg_right (by positivity)

theorem back (g : Compared B X e) (he : 0 ≤ e) :
    speed B.H (act B.r X) ≤ speed B.H X + 10*e := by
  apply rotate_bound turn.symm he
  intro j
  rw [← inv_inv B.r,disp_ad]
  fin_cases j
  · exact g 3
  · exact g 4
  · exact le_add_of_nonneg_right (by positivity)
  · change disp (ad B.r⁻¹ (ad B.r B.c)) X ≤ disp B.c X + _
    rw [ad_cancel']
    exact le_add_of_nonneg_right (by positivity)
  · exact g 5

theorem shear (g : Compared B X e) (he : 0 ≤ e) :
    speed B.H (act B.t⁻¹ X) ≤ 9*speed B.H X + 5*e := by
  apply exception he 3
  · rw [disp_ad]
    apply (g 10).trans
    apply add_le_add_left
    change disp (ck (ck B.c B.a) (ck B.b B.d1)) X ≤ _
    have v : disp B.c X + disp B.a X + disp B.b X + disp B.d1 X ≤ 2*speed B.H X :=
      Moves.four_sum (initial B) X
    linarith only [disp_ck (ck B.c B.a) (ck B.b B.d1) X,disp_ck B.c B.a X,
      disp_ck B.b B.d1 X,v]
  intro j hj
  rw [disp_ad]
  fin_cases j
  · exact g 6
  · exact g 7
  · exact g 8
  · exact (hj rfl).elim
  · exact g 9

#print axioms rotate
#print axioms back
#print axioms shear
end MIPStar.Connes.Hinge
