module

public import Connes.WideGate

@[expose] public section
/-! DUO §1. Simultaneously transport all 72 compatible outer cells.
Only an irrelevant sign can depend on the remote outcome. -/
namespace MIPStar.Connes.Wide
open Square ThomGame.Analysis Matrix
open Win (sign colsign gray)
open Nine (start times factor factor_norm)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Magic T ε)

structure Moves (g : Magic T ε) where
  left : J → I → U d
  right : J → I → U k
  initial : ∀ a, left 0 a = g.F (gray a)
  alice : ∀ x, x ≠ 0 → ∀ a, Close (105*ε) ((left x a).val * start g)
    ((2:ℂ) • (target g x a * start g))
  bob : ∀ j b, Close (72*ε) (start g * (right j b).val)
    (factor • L (g.F (lo j b)) (base g j b * Nine.cell g j b))

theorem available : Nonempty (Moves g) := by
  have w (x : J) (a : I) : ∃ u : U d, (x=0 → u = g.F (gray a)) ∧
      (x ≠ 0 → Close (105*ε) (u.val * start g) ((2:ℂ) • (target g x a * start g))) := by
    by_cases h : x=0
    · exact ⟨_,fun _ => rfl,fun q => False.elim (q h)⟩
    obtain ⟨u,t⟩ := to_alice g x h a
    exact ⟨u,fun q => False.elim (h q),fun _ => t⟩
  choose u hu using w
  choose v hv using to_bob g
  exact ⟨⟨u,v,fun a => (hu 0 a).1 rfl,fun x h a => (hu x a).2 h,hv⟩⟩

theorem first (j : J) (a b : I) (h : sign a j = colsign b j 0) :
    ∃ f : Bool, Close (32*ε)
      (L (g.F (gray a)) (L (g.F (lo j b)) (base g j b * Nine.cell g j b)))
      (pm f • ((g.p 0).P a * T * Nine.cell g j b)) := by
  rw [← Square.L_mul,g.F_mul,show (g.p 0).P a = (g.p 0).E (gray a) by
    rw [Obs.E,gray_gray]]
  rcases locate a j b h with e|e
  · refine ⟨false,?_⟩
    rw [e,plus_self,g.F_zero,L_one,show pm false = 1 from rfl,one_smul]
    exact (Close.refl _).mono (by linarith only [g.pos])
  refine ⟨sign b 1,?_⟩
  rw [e,plus_flip,show plus (lo j b) (hi j b) = move j from plus_ends j (Win.side (some j) b)]
  exact connects g j b

theorem shifted (x : J) (hx : x ≠ 0) (j : J) (a b : I)
    (h : sign a j = colsign b j x) :
    ∃ f : Bool, Close (48*ε)
      ((2:ℂ) • (target g x a * L (g.F (lo j b)) (base g j b * Nine.cell g j b)))
      (pm f • (target g x a * T * Nine.cell g j b)) := by
  obtain ⟨f,t⟩ := fixes_any g x hx a (lo j b)
  have r := times (t.rproj ((g.q j).proj b)) 2
  rw [Complex.norm_ofNat,L,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.smul_mul,
    smul_comm (2:ℂ) (pm f)] at r
  refine ⟨f,?_⟩
  exact (r.trans ((double g x hx j a b h).pm _)).mono (by linarith)

namespace Moves
variable {g} (t : Moves g)

theorem route (x j : J) (a b : I) (h : sign a j = colsign b j x) :
    ∃ f : Bool, Close (345*ε) ((t.left x a).val * start g * (t.right j b).val)
      (factor • (pm f • ((g.p x).P a * T * (g.q j).P b))) := by
  by_cases hx : x=0
  · subst x
    obtain ⟨f,w⟩ := first g j a b h
    have p := (t.bob j b).left (g.F (gray a))
    rw [Matrix.mul_smul] at p
    refine ⟨f,?_⟩
    rw [t.initial,Matrix.mul_assoc (g.F _).val]
    exact (p.trans (times w factor)).mono (by nlinarith only [g.pos,factor_norm])
  obtain ⟨f,w⟩ := shifted g x hx j a b h
  have p := (t.alice x hx a).right (t.right j b)
  rw [Matrix.smul_mul,Matrix.mul_assoc (target g x a)] at p
  have q := times ((t.bob j b).lproj ((g.p x).proj a)) 2
  rw [Matrix.mul_smul,smul_comm (2:ℂ) factor,Complex.norm_ofNat] at q
  refine ⟨f,?_⟩
  exact ((p.trans q).trans (times w factor)).mono (by nlinarith only [g.pos,factor_norm])

#print axioms route
end Moves
end
end MIPStar.Connes.Wide
