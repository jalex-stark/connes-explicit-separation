module

public import Connes.ResidueGap

@[expose] public section
/-! SKEW §3. Keep the quadratic cost of each slide from RESIDUE,
including both signs of the letter. -/
namespace MIPStar.Connes.Skew
open Crown Crown.Grid ConnesSeven ThomGame.Analysis Residue
variable {d : ℕ} {x y c : UnitaryMatrix d} {δ : ℝ}

noncomputable def fare (n : ℕ) := ((n:ℝ)^2+3*n+1)/2

private theorem shuffle (base : Near (2*δ) (x*y) (y*x*c))
    (hc : Near δ (ck c y) 1) (n : ℕ) :
    Near ((((n : ℝ)^2+3*n)/2)*δ) (x*y^n) (y^n*x*c^n) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, zero_mul, mul_zero, zero_div]
    exact .refl _
  | succ n ih =>
    have k := (hc.pass n).left (y^n*x)
    rw [← mul_assoc, ← mul_assoc] at k
    have t := (ih.right y).trans k
    have m := (base.left (y^n)).right (c^n)
    rw [← mul_assoc (y^n) x, ← mul_assoc (y^n) (y*x), ← mul_assoc (y^n) y,
      ← pow_succ, mul_assoc (y^(n+1)*x), ← pow_succ'] at m
    have v := t.trans m
    rw [mul_assoc x, ← pow_succ] at v
    apply v.mono
    push_cast
    exact le_of_eq (by ring)

private theorem bound (n : ℕ)
    (p : (Near (2*δ) (x*y) (y*x*c) ∧ Near δ (ck c y) 1) ∨
      (Near δ (ck x y) 1 ∧ Near δ c 1)) :
    Near (fare n * δ) (x*y^n) (y^n*x*c^n) := by
  rcases p with ⟨a,b⟩ | ⟨a,b⟩
  · apply (shuffle a b n).mono
    unfold fare
    linarith only [b.pos]
  · have v := (b.pow n).symm.left (y^n*x)
    rw [one_pow,mul_one] at v
    apply (((Near.swap a).pass n).symm.trans v).mono
    have l : (n:ℝ)+n ≤ fare n := by
      unfold fare
      linarith only [sq_nonneg ((n:ℝ)-1/2)]
    simpa only [add_mul] using mul_le_mul_of_nonneg_right l a.pos

theorem slides (p : Clean δ x y) (n : ℕ) :
    Near (fare n * δ) (x*y^n) (y^n*x*ck x y^n) ∧
    Near (fare n * δ) (x*(y⁻¹)^n) ((y⁻¹)^n*x*((ck x y)⁻¹)^n) := by
  constructor <;> apply bound n <;> rcases p.rel with h | h
  · left
    exact ⟨by simpa [one_add_one_eq_two] using h.shuffle 1,h.second⟩
  · exact Or.inr ⟨h,h⟩
  · left
    have a := (Near.ck_one.mp h.first.inv_first).left y⁻¹
    rw [show y⁻¹*((ck x y)⁻¹*x) = x*y⁻¹ by unfold ck; group,← mul_assoc y⁻¹ x] at a
    exact ⟨a.mono (by linarith only [p.ox.pos]),
      Near.swap (Near.swap h.second.inv_first).inv_first⟩
  · exact Or.inr ⟨Near.swap (Near.swap h).inv_first,by simpa only [inv_one] using h.inv⟩

#print axioms slides
end MIPStar.Connes.Skew
