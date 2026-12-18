module

public import Connes.Prism.Transfer
public import Connes.Prism.Activate

@[expose] public section
/-! A sign is supplied by a primary report, two complementary reports
at stage zero, or two anticommuting reports at a later stage. -/
namespace MIPStar.Connes.Prism

open Matrix ThomGame.Analysis Square Trit Clip
noncomputable section
variable {d k l w : ℕ} {δ η : ℝ}

inductive Lens (l : ℕ) where
  | key (i : Fin l) (p : K)
  | pair (i j : Fin l) (p q : K) (n : ℕ)

abbrev Plan (l w : ℕ) := Fin w → Lens l

def Lens.stage : Lens l → ℕ
  | .key _ _ => 0
  | .pair _ _ _ _ n => n

def Lens.index : Lens l → Probe l
  | .key i _ => .key i
  | .pair i j _ _ _ => .pair i j

def Lens.direct : Lens l → Bool
  | .key _ _ => true
  | .pair .. => false

def covers (s : Scheme l w) (y : Fin w) : Lens l → Bool
  | .key i p => (s i).key == (y,p)
  | .pair i j p q n =>
    decide ((y,p) ∈ (s i).tests) && decide ((y,q) ∈ (s j).tests) &&
      (decide (n ≠ 0) || ((s j).key == ((s i).key.1,opp (s i).key.2)))

def valid (s : Scheme l w) (f : Plan l w) :=
  ((List.finRange w).all fun y => covers s y (f y)) &&
  ((List.finRange l).all fun i => (f (s i).key.1).direct)

def cut (s : Scheme l w) (f : Plan l w) (n : ℕ) : Scheme l w :=
  fun i => ⟨(s i).key,(s i).tests.filter fun t => decide ((f t.1).stage ≤ n)⟩

def complete (f : Plan l w) (n : ℕ) :=
  (List.finRange w).all fun y => decide ((f y).stage ≤ n)

variable {s : Scheme l w} {f : Plan l w}

theorem valid.good (h : valid s f = true) (y : Fin w) : covers s y (f y) = true := by
  rw [valid,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1 y (by simp)

theorem valid.base (h : valid s f = true) (i : Fin l) : (f (s i).key.1).stage = 0 := by
  rw [valid,Bool.and_eq_true] at h
  have t := List.all_eq_true.mp h.2 i (by simp)
  cases e : f (s i).key.1 with
  | key j p => rfl
  | pair j u p q n => simp [e,Lens.direct] at t

theorem passed (h : valid s f = true) (y : Fin w) (z : (f y).stage = 0) :
    tells (cut s f 0) y (f y).index = true := by
  have g := valid.good h y
  cases e : f y with
  | key i p =>
    simp only [e,covers,beq_iff_eq] at g
    simp [tells,cut,Lens.index,g]
  | pair i j p q n =>
    simp only [e,Lens.stage] at z
    subst n
    simp [e,covers] at g
    change ((s j).key == ((s i).key.1,opp (s i).key.2) &&
      tagged (cut s f 0 i) y && tagged (cut s f 0 j) y) = true
    rw [Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨beq_iff_eq.mpr g.2,?_⟩,?_⟩
    · exact List.any_eq_true.mpr ⟨(y,p),List.mem_filter.mpr ⟨g.1.1,by
        simp [e,Lens.stage]⟩,by simp⟩
    · exact List.any_eq_true.mpr ⟨(y,q),List.mem_filter.mpr ⟨g.1.2,by
        simp [e,Lens.stage]⟩,by simp⟩

def Tested (s : Scheme l w) (T : Rect d k) (X : Fin l → Obs d)
    (y : Fin w) (Q : Obs k) (δ : ℝ) :=
  ∀ r ∈ rules s, r.y = y → ∀ a b, r.accept a b = false →
    size (face (X r.x) a*T*reply Q b) ≤ δ

theorem Tested.mono {T : Rect d k} {X : Fin l → Obs d} {y : Fin w} {Q : Obs k}
    (h : Tested s T X y Q δ) (t : δ ≤ η) : Tested s T X y Q η :=
  fun r u e i j z => (h r u e i j z).trans t

theorem restrict_rules {n : ℕ} {r : Clip.Check l w} (h : valid s f = true)
    (e : r ∈ rules (cut s f n)) : r ∈ rules s ∧ (f r.y).stage ≤ n := by
  obtain ⟨i,_,u⟩ := List.mem_flatMap.mp e
  rcases List.mem_cons.mp u with t|t
  · subst r
    exact ⟨first s i,(valid.base h i).le.trans (Nat.zero_le _)⟩
  · obtain ⟨z,k,rfl⟩ := List.mem_map.mp t
    obtain ⟨a,b⟩ := List.mem_filter.mp k
    exact ⟨next_test s i a,of_decide_eq_true b⟩

theorem expand {n : ℕ} (h : complete f n = true) : cut s f n = s := by
  have u (i : Fin l) : (s i).tests.filter (fun t => decide ((f t.1).stage ≤ n)) =
      (s i).tests := by
    apply List.filter_eq_self.mpr
    intro t _
    exact List.all_eq_true.mp h t.1 (by simp)
  funext i
  rw [cut,u]

end
end MIPStar.Connes.Prism
