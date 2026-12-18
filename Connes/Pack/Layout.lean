module

public import Connes.ClipQuery

@[expose] public section
/-! Two ternary questions with complementary primary selectors form a
single four-way question. Each answer names the active question and
its binary refinement. -/
namespace MIPStar.Connes.Pack

open Square Trit

abbrev Layout (d w : ℕ) := Clip.Scheme (d*2) w

variable {d w : ℕ}

theorem yes_no : ∀ p : K, p = 0 ∨ p = 1 := by decide

def pos (x : Fin d) (p : K) : Fin (d*2) := ⟨x.val*2+p.val,by omega⟩
def place (i : Fin (d*2)) : Fin d := ⟨i.val/2,by omega⟩
def branch (i : Fin (d*2)) : K := ⟨i.val%2,by omega⟩

theorem place_pos (x : Fin d) (p : K) : place (pos x p) = x := by
  ext
  simp only [place,pos]
  omega

theorem branch_pos (x : Fin d) (p : K) : branch (pos x p) = p := by
  ext
  simp only [branch,pos]
  omega

theorem pos_place (i : Fin (d*2)) : pos (place i) (branch i) = i := by
  ext
  simp only [place,pos,branch]
  omega

def fold (p : K) (a : I) : J := if split 0 a = p then slot (split 1 a) else 2

theorem fold_0 : fold 0 = ![0,1,2,2] := by funext a; fin_cases a <;> rfl
theorem fold_1 : fold 1 = ![2,2,0,1] := by funext a; fin_cases a <;> rfl
theorem fold_surj : ∀ p j, ∃ a, fold p a = j := by decide

def paired (s : Layout d w) : Bool :=
  (List.finRange d).all fun x =>
    ((s (pos x 0)).key.2 == 0) &&
    ((s (pos x 1)).key == ((s (pos x 0)).key.1,1))

def main (s : Layout d w) (x : Fin d) := (s (pos x 0)).key.1

theorem pair_key {s : Layout d w} (h : paired s = true) (x : Fin d) (p : K) :
    (s (pos x p)).key = (main s x,p) := by
  have r := List.all_eq_true.mp h x (by simp)
  simp only [Bool.and_eq_true,beq_iff_eq] at r
  rcases yes_no p with rfl|rfl
  · exact Prod.ext rfl r.1
  · exact r.2

/-- A bit is read either as a primary or from both sets of slots. -/
inductive View (d : ℕ)
  | key (x : Fin d)
  | tags (x : Fin d) (p q : K)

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
