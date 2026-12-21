import Connes.Pack.Layout
import Deprecated.Connes.WireGame

/-! Declarations formerly in `Connes.Pack.Layout` that no main theorem uses. -/

/-! Two ternary questions with complementary primary selectors form a
single four-way question. Each answer names the active question and
its binary refinement. -/
namespace MIPStar.Connes.Pack

open Square Trit

variable {d w : ℕ}

theorem fold_0 : fold 0 = ![0,1,2,2] := by funext a; fin_cases a <;> rfl
theorem fold_1 : fold 1 = ![2,2,0,1] := by funext a; fin_cases a <;> rfl

def View.x : View d → Fin d
  | .key x | .tags x _ _ => x

def View.read : View d → I → K
  | .key _ => split 0
  | .tags _ p q => ![p,opp p,q,opp q]

def View.probe : View d → Clip.Probe (d*2)
  | .key x => .key (pos x 0)
  | .tags x _ _ => .pair (pos x 0) (pos x 1)

def tells (s : Layout d w) (y : Fin w) : View d → Bool
  | .key x => main s x == y
  | .tags x p q => decide ((y,p) ∈ (s (pos x 0)).tests) &&
      decide ((y,q) ∈ (s (pos x 1)).tests)

def exposed (s : Layout d w) (f : Fin w → View d) :=
  (List.finRange w).all fun y => tells s y (f y)

variable {s : Layout d w} {f : Fin w → View d}

theorem signal (g : paired s = true) (e : exposed s f = true) :
    Clip.supplied s (fun y => (f y).probe) = true := by
  apply List.all_eq_true.mpr
  intro y hy
  have t := List.all_eq_true.mp e y hy
  change Clip.tells s y (f y).probe = true
  cases a : f y with
  | key x =>
    rw [a] at t
    exact t
  | tags x p q =>
    simp only [a,tells,Bool.and_eq_true,decide_eq_true_eq] at t
    simp only [View.probe,Clip.tells,pair_key g,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨rfl,List.any_eq_true.mpr ⟨(y,p),t.1,by simp⟩⟩,
      List.any_eq_true.mpr ⟨(y,q),t.2,by simp⟩⟩

end MIPStar.Connes.Pack
