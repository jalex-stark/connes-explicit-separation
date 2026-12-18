module

public import Connes.WireGame

@[expose] public section
/-! CLIP §1. A question is ternary. The primary bit says whether
the answer is active. When active, each other comparison asks for
the same second bit, up to a fixed reversal. -/
namespace MIPStar.Connes.Clip

open Square Trit
variable {l w : ℕ}

abbrev Pin (w : ℕ) := Fin w × K

structure Request (w : ℕ) where
  key : Pin w
  tests : List (Pin w)

abbrev Scheme (l w : ℕ) := Fin l → Request w
abbrev Check (l w : ℕ) := Rule 3 2 (Fin l) (Fin w)

def primary (p : K) (a : J) (r : K) := decide (r = p ↔ a ≠ 2)
def secondary (p : K) (a : J) (r : K) :=
  decide (a = 2 ∨ (r = p ↔ a = 0))

def line (i : Fin l) (d : Request w) : List (Check l w) :=
  ⟨i,d.key.1,primary d.key.2⟩ :: d.tests.map fun t => ⟨i,t.1,secondary t.2⟩

def rules (s : Scheme l w) := (List.finRange l).flatMap fun i => line i (s i)

def spec (s : Scheme l w) := Rule.spec (Equiv.refl _) (Equiv.refl _) (rules s)
def game (s : Scheme l w) := (spec s).game

theorem first (s : Scheme l w) (i : Fin l) :
    (⟨i,(s i).key.1,primary (s i).key.2⟩ : Check l w) ∈ rules s :=
  List.mem_flatMap.mpr ⟨i,by simp,List.mem_cons_self⟩

theorem next_test (s : Scheme l w) (i : Fin l) {t : Pin w} (h : t ∈ (s i).tests) :
    (⟨i,t.1,secondary t.2⟩ : Check l w) ∈ rules s :=
  List.mem_flatMap.mpr ⟨i,by simp,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,h,rfl⟩)⟩

theorem positive [NeZero l] (s : Scheme l w) : 0 < (spec s).pairs.length := by
  have bad : primary (s 0).key.2 2 (s 0).key.2 = false := by simp [primary]
  exact List.length_pos_of_mem
    (Rule.fails (Equiv.refl _) (Equiv.refl _) (rules s) (first s 0) bad).1

/-- Each old implication must follow from one of the retained
comparisons of the simulated ternary question. -/
def forbids (d : Request w) (y : Fin w) (a : J) (b : K) :=
  ((y == d.key.1) && !primary d.key.2 a b) ||
    d.tests.any fun t => (y == t.1) && !secondary t.2 a b

/-- A probe points at a primary selector, or at a pair of complementary
selectors which each test the desired bit on their own branches. -/
inductive Probe (l : ℕ) where
  | key (i : Fin l)
  | pair (i j : Fin l)

def tagged (d : Request w) (y : Fin w) := d.tests.any fun t => t.1 == y

def tells (s : Scheme l w) (y : Fin w) : Probe l → Bool
  | .key i => (s i).key.1 == y
  | .pair i j => (s j).key == ((s i).key.1,opp (s i).key.2) &&
      tagged (s i) y && tagged (s j) y

def supplied (s : Scheme l w) (p : Fin w → Probe l) :=
  (List.finRange w).all fun y => tells s y (p y)

/-- The omitted question may select either branch of either bit. -/
inductive Recipe (l w : ℕ) where
  | use (i : Fin l)
  | solo (p : Pin w)
  | both (p t : Pin w) (i : Fin l)

def linked (d : Request w) (x y : Fin w) :=
  ((x == d.key.1) && tagged d y) || ((y == d.key.1) && tagged d x)

def allowed (s : Scheme l w) : Recipe l w → Bool
  | .both p t i => linked (s i) p.1 t.1
  | _ => true

def target (s : Scheme l w) : Recipe l w → Request w
  | .use i => s i
  | .solo p => ⟨p,[]⟩
  | .both p t _ => ⟨p,[t]⟩

#print axioms positive

end MIPStar.Connes.Clip
