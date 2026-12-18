module

public import Connes.CrownPowers

@[expose] public section
/-! RESIDUE §1. Keep an actual commutation law as an alternative to two
centrality laws. We need to sort powers of both signs. -/
namespace MIPStar.Connes.Residue

open Crown Crown.Grid ConnesSeven ThomGame.Analysis

variable {d : ℕ} {x y c : UnitaryMatrix d} {δ : ℝ}

structure Clean (δ : ℝ) (x y : UnitaryMatrix d) : Prop where
  ox : Near δ (x^19) 1
  oy : Near δ (y^19) 1
  rel : Pair δ x y ∨ Near δ (ck x y) 1

theorem Clean.pair (p : Clean δ x y) : Pair (2*δ) x y :=
  p.rel.elim (fun g => g.mono (by linarith only [p.ox.pos])) Pair.of_comm

theorem Clean.symm (p : Clean δ x y) : Clean δ y x :=
  ⟨p.oy,p.ox,p.rel.imp Pair.symm Near.swap⟩

theorem Clean.conj (p : Clean δ x y) (r : UnitaryMatrix d) :
    Clean δ (ad r x) (ad r y) := by
  have a := p.ox.conj r
  have b := p.oy.conj r
  rw [ad_pow, ad_one] at a b
  refine ⟨a,b,p.rel.imp (fun h => ?_) (fun h => h.conjugate_one r)⟩
  exact (h.rotate (r:=r) (.refl _) (.refl _)).mono (by linarith)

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

private theorem bound (n : ℕ) (hn : n ≤ 18)
    (p : (Near (2*δ) (x*y) (y*x*c) ∧ Near δ (ck c y) 1) ∨
      (Near δ (ck x y) 1 ∧ Near δ c 1)) :
    Near (189*δ) (x*y^n) (y^n*x*c^n) := by
  have u : (n : ℝ) ≤ 18 := by exact_mod_cast hn
  rcases p with ⟨a,b⟩ | ⟨a,b⟩
  · apply (shuffle a b n).mono
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) n]) b.pos
  · have v := (b.pow n).symm.left (y^n*x)
    rw [one_pow,mul_one] at v
    apply (((Near.swap a).pass n).symm.trans v).mono
    linarith only [mul_le_mul_of_nonneg_right u a.pos,a.pos]

theorem Clean.slides (p : Clean δ x y) (n : ℕ) (hn : n ≤ 18) :
    Near (189*δ) (x*y^n) (y^n*x*ck x y^n) ∧
    Near (189*δ) (x*(y⁻¹)^n) ((y⁻¹)^n*x*((ck x y)⁻¹)^n) := by
  constructor <;> apply bound n hn <;> rcases p.rel with h | h
  · left
    exact ⟨by simpa [one_add_one_eq_two] using h.shuffle 1,h.second⟩
  · exact Or.inr ⟨h,h⟩
  · left
    have a := (Near.ck_one.mp h.first.inv_first).left y⁻¹
    rw [show y⁻¹*((ck x y)⁻¹*x) = x*y⁻¹ by unfold ck; group,← mul_assoc y⁻¹ x] at a
    exact ⟨a.mono (by linarith only [p.ox.pos]),
      Near.swap (Near.swap h.second.inv_first).inv_first⟩
  · exact Or.inr ⟨Near.swap (Near.swap h).inv_first,by simpa only [inv_one] using h.inv⟩

#print axioms Clean.slides
end MIPStar.Connes.Residue
