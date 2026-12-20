import Connes.Phase3Obstruction.DawnLamp

/-! Move x through a string ending in y. In contrast to a central
power at the right end of the word, no y commutations are left at
the next y shift. The slide here costs n(n−1)/2 in one direction
and n(n+1)/2 in the other. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Slide
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
open Atlas (Section)
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 2100
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

def step (v : ℝ) := 4*v
def bend (b v h : ℝ) := b+4*h+2*v

variable (p : Section D x y a b v h o)
include p

theorem shuffle (n : ℕ) :
    WeightedNear D (bend b v h*(n:ℝ)*(n-1)/2+step v*n)
      (x * y ^ n) (ck x y ^ n * y ^ n * x) := by
  induction n with
  | zero =>
    simp only [pow_zero,one_mul,mul_one,Nat.cast_zero,zero_div,add_zero,mul_zero,zero_mul]
    exact .refl _ _
  | succ n ih =>
    let z := ck x y
    have t := ih.left (z*y)
    have hx : z*y*(x*y^n) = x*y^(n+1) := by
      rw [pow_succ',←mul_assoc,show z*y*x=x*y by unfold z ck;group,mul_assoc]
    rw [hx] at t
    have m := ((Section.pass p.second p.dc n).symm.left z).right (y^n*x)
    have e : z*(y*z^n)*(y^n*x)=z*y*(z^n*y^n*x) := by simp only [mul_assoc]
    have f : z*(z^n*y)*(y^n*x)=z^(n+1)*y^(n+1)*x := by
      rw [pow_succ',pow_succ'];simp only [mul_assoc]
    rw [e,f] at m
    apply (t.trans m).mono
    rw [Nat.cast_succ]
    have u := (disp_pow y n D).trans (mul_le_mul_of_nonneg_left p.dy (Nat.cast_nonneg n))
    unfold step bend
    linarith only [p.dx,p.hv,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) p.hh,u,disp_mul (y^n) x D]

theorem backwards (n : ℕ) :
    WeightedNear D (bend b v h*(n:ℝ)*(n+1)/2+step v*n)
      (x*(y⁻¹)^n) (((ck x y)⁻¹)^n*(y⁻¹)^n*x) := by
  induction n with
  | zero =>
    simp only [pow_zero,one_mul,mul_one,Nat.cast_zero,zero_div,add_zero,mul_zero,zero_mul]
    exact .refl _ _
  | succ n ih =>
    let z := ck x y
    have t := ih.left (y⁻¹*z⁻¹)
    have hx : y⁻¹*z⁻¹*(x*(y⁻¹)^n) = x*(y⁻¹)^(n+1) := by
      rw [pow_succ',←mul_assoc,show y⁻¹*z⁻¹*x=x*y⁻¹ by unfold z ck;group,mul_assoc]
    rw [hx] at t
    have m := (Section.pass p.second p.dc (n+1)).inv.right ((y⁻¹)^n*x)
    have e : (z^(n+1)*y)⁻¹*((y⁻¹)^n*x)=y⁻¹*z⁻¹*((z⁻¹)^n*(y⁻¹)^n*x) := by
      rw [mul_inv_rev,←inv_pow,pow_succ'];simp only [mul_assoc]
    have f : (y*z^(n+1))⁻¹*((y⁻¹)^n*x)=(z⁻¹)^(n+1)*(y⁻¹)^(n+1)*x := by
      rw [mul_inv_rev,←inv_pow,pow_succ' y⁻¹];simp only [mul_assoc]
    rw [e,f] at m
    apply (t.trans m).mono
    have u := (disp_pow y⁻¹ n D).trans (mul_le_mul_of_nonneg_left
      ((disp_inv y D).le.trans p.dy) (Nat.cast_nonneg n))
    have j := (disp_mul (ck x y ^ (n+1)) y D).trans (add_le_add (p.dc_pow _) p.dy)
    rw [Nat.cast_succ] at j ⊢
    unfold step bend
    linarith only [p.dx,p.hv,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) p.hh,u,disp_mul ((y⁻¹)^n) x D,j]

#print axioms shuffle
#print axioms backwards
end
end MIPStar.Connes.Phase3Obstruction.Dawn.Slide
