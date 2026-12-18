module

public import Connes.Cross.Collect

@[expose] public section
/-! Seeding the directed estimates from the magic square. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Trit Clip
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {p q r : Pin w}

/-- The two product orders of a fully measured row. -/
structure Row (g : Registers T Q δ) (p q r : Pin w) : Prop where
  first : AtVec T (4096*δ) (g.u p * g.u q) (g.u r)
  second : AtVec T (4096*δ) (g.u q * g.u p) (g.u r)

theorem close_row (a : g.Branch p q r) (b : g.Branch (flip p) q (flip r))
    (t : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p)) : Row g p q r := by
  have s := g.branch_two a b
  exact ⟨(t.trans s).mono (by linarith),s.mono (by have := g.nonneg; linarith)⟩

theorem Row.law (s : J → Fin w) (h : Row g (s 0,0) (s 1,0) (s 2,0))
    (i j m : J) (e : apart i j m) :
    AtVec T (8192*δ) (g.u (s i,0) * g.u (s j,0)) (g.u (s m,0)) := by
  have n := g.nonneg
  have l := h.first.left (g.u (s 0,0))
  have t := h.second.left (g.u (s 1,0))
  rw [← mul_assoc,Registers.involution,one_mul] at l t
  have v := h.first.right (g.mirrored (s 1,0))
  have u := h.second.right (g.mirrored (s 0,0))
  rw [mul_assoc,Registers.involution,mul_one] at v u
  have which : ∀ i j m, apart i j m →
      (i=0 ∧ j=1 ∧ m=2) ∨ (i=1 ∧ j=0 ∧ m=2) ∨ (i=0 ∧ j=2 ∧ m=1) ∨
      (i=1 ∧ j=2 ∧ m=0) ∨ (i=2 ∧ j=1 ∧ m=0) ∨ (i=2 ∧ j=0 ∧ m=1) := by decide
  rcases which _ _ _ e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact h.first.mono (by linarith)
  · exact h.second.mono (by linarith)
  · exact l.symm.mono (by linarith)
  · exact t.symm.mono (by linarith)
  · exact v.symm.mono (by linarith)
  · exact u.symm.mono (by linarith)

theorem combine_four {a b c e f h j : U d} {s t : U k}
    (h₁ : AtVec T (4096*δ) (a*b) c) (h₂ : AtVec T (4096*δ) (e*f) h)
    (h₃ : AtVec T (4096*δ) (c*h) j) (m : Step (80*δ) T T e s)
    (n : Step (80*δ) T T f t) :
    AtVec T (12608*δ) ((a*b)*(e*f)) j := by
  have u := (h₁.right m).right n
  rw [mul_assoc (a*b),mul_assoc c] at u
  exact ((u.trans (h₂.left c)).trans h₃).mono (by linarith only)

theorem exchange {a b c e j : U d} {v : U k}
    (q : AtVec T (12608*δ) ((a*b)*(c*e)) (-j))
    (p : AtVec T (12608*δ) ((a*c)*(b*e)) j)
    (m : Step (80*δ) T T e v) (h : 0 ≤ δ) :
    AtVec T (65536*δ) (b*c) (-(c*b)) := by
  have z := (q.trans p.neg.symm).left a⁻¹
  rw [prod_neg,mul_assoc a,mul_assoc a,inv_mul_cancel_left,
    inv_mul_cancel_left,← mul_assoc,← mul_assoc c,← neg_prod] at z
  exact (z.cancel_right m).mono (by linarith only [h])

theorem magic_anti {a b c d e f h i j : Pin w}
    (r : Row g a b c) (s : Row g d e f) (t : Row g h i j)
    (l : Row g a d h) (m : Row g b e i) (z : Row g c f (flip j)) :
    Slide T (65536*δ) (g.u b) (g.u d) true := by
  have p := combine_four l.first m.first t.first (g.mirrored b) (g.mirrored e)
  have k := z.first
  rw [Registers.flipped] at k
  have q := combine_four r.first s.first k (g.mirrored d) (g.mirrored e)
  exact exchange q p (g.mirrored e) g.nonneg

end
end MIPStar.Connes.Cross
