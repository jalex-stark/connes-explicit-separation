import Connes.Pack.Layout
import Connes.Sync.Mirror

/-! There is one rectangular game and one symmetric synchronous game.
Each folds both complementary requests into one answer. The synchronous
version also reads each binary question from a designated four-way one. -/
namespace MIPStar.Connes.Pack

open Square
variable {d w : ℕ} (s : Layout d w) (f : Fin w → View d)

abbrev PairTest (d w : ℕ) := Rule 4 2 (Fin d) (Fin w)

def liftRule (r : Clip.Check (d*2) w) : PairTest d w :=
  ⟨place r.x,r.y,fun a b => r.accept (fold (branch r.x) a) b⟩

def pairs := (Clip.rules s).map liftRule
def sheet := Rule.spec (Equiv.refl _) (Equiv.refl _) (pairs s)
def rect : CGame := (sheet s).game

theorem lifted {r : Clip.Check (d*2) w} (h : r ∈ Clip.rules s) :
    liftRule r ∈ pairs s := List.mem_map.mpr ⟨r,h,rfl⟩

theorem rect_bad {r : Clip.Check (d*2) w} (h : r ∈ Clip.rules s) {a : I} {b : K}
    (e : r.accept (fold (branch r.x) a) b = false) :
    (place r.x,r.y) ∈ (sheet s).pairs ∧ (sheet s).test (place r.x) r.y a b = false :=
  Rule.fails _ _ _ (lifted s h) e

theorem primary_mem (g : paired s = true) (x : Fin d) (p : K) :
    (⟨x,main s x,fun a b => Clip.primary p (fold p a) b⟩ : PairTest d w) ∈ pairs s := by
  have e := lifted s (Clip.first s (pos x p))
  simpa only [liftRule,place_pos,branch_pos,pair_key g] using e

theorem positive [NeZero d] (g : paired s = true) : 0 < (sheet s).pairs.length :=
  List.length_pos_of_mem (Rule.fails (Equiv.refl _) (Equiv.refl _) _
    (primary_mem s g 0 0) (i := 0) (j := 1) rfl).1

end MIPStar.Connes.Pack
