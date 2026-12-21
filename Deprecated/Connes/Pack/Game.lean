import Connes.Pack.Game
import Deprecated.Connes.Pack.Layout
import Deprecated.Connes.Sync.Mirror

/-! Declarations formerly in `Connes.Pack.Game` that no main theorem uses. -/

/-! There is one rectangular game and one symmetric synchronous game.
Each folds both complementary requests into one answer. The synchronous
version also reads each binary question from a designated four-way one. -/
namespace MIPStar.Connes.Pack

open Square
variable {d w : ℕ} (s : Layout d w) (f : Fin w → View d)

abbrev TwinTest (d : ℕ) := Rule 4 4 (Fin d) (Fin d)

def readRule (r : PairTest d w) : TwinTest d :=
  ⟨r.x,(f r.y).x,fun a b => r.accept a ((f r.y).read b)⟩

def twins := (pairs s).map (readRule f)

theorem rect_length : (sheet s).pairs.length ≤ (Clip.rules s).length := by
  apply (Rule.mass _ _ _).trans
  rw [pairs,List.length_map]

def diagonal := (twins s f).all fun r =>
  decide (r.x ≠ r.y) || (List.finRange 4).all (fun a => r.accept a a)

theorem extra_mem (x : Fin d) (a : K) {y : Fin w} {b : K}
    (h : (y,b) ∈ (s (pos x a)).tests) :
    (⟨x,y,fun i j => Clip.secondary b (fold a i) j⟩ : PairTest d w) ∈ pairs s := by
  have e := lifted s (Clip.next_test s (pos x a) h)
  simpa only [liftRule,place_pos,branch_pos] using e

theorem reveals (g : paired s = true) (e : exposed s f = true)
    (y : Fin w) (a : I) (b : K) (bad : (f y).read a ≠ b) :
    (sheet s).test (f y).x y a b = false := by
  have t := List.all_eq_true.mp e y (by simp)
  cases h : f y with
  | key x =>
    rw [h] at t bad
    have u : main s x = y := beq_iff_eq.mp t
    have v := primary_mem s g x 0
    rw [u] at v
    have k : ∀ a b, Trit.split 0 a ≠ b → Clip.primary 0 (fold 0 a) b = false := by decide
    exact (Rule.fails _ _ _ v (i := a) (j := b) (k a b bad)).2
  | tags x p q =>
    rw [h] at bad
    simp only [h,tells,Bool.and_eq_true,decide_eq_true_eq] at t
    have k : ∀ p q a b, (![p,Trit.opp p,q,Trit.opp q] : I → K) a ≠ b →
        Clip.secondary p (fold 0 a) b = false ∨ Clip.secondary q (fold 1 a) b = false :=
      by decide
    rcases k p q a b bad with v|v
    · exact (Rule.fails _ _ _ (extra_mem s x 0 t.1) (i := a) (j := b) v).2
    · exact (Rule.fails _ _ _ (extra_mem s x 1 t.2) (i := a) (j := b) v).2

#print axioms reveals

end MIPStar.Connes.Pack
