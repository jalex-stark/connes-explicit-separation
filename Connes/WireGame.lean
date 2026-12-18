module

public import Connes.FiniteRules
public import Connes.WireLabels
public import Connes.TritMass

@[expose] public section
/-! WIRE §1. Alice reads either one branch of a split gate or one
physical side of an old box. Bob reports just one sign of a gate.
Reusing that sign can identify constraints coming from several gates. -/
namespace MIPStar.Connes.Wire

open Square Win Trit
variable {n m w : ℕ} (c : Board n m) (s : Plan n w)

abbrev Test (n m w : ℕ) := Rule 3 2 (A n m) (Fin w)

def rowRule (x : Fin n) (p : K) (j : J) : Test n m w :=
  ⟨mainQ x p,s.addr x j,row_ok (key c x) p j⟩

def calRule (y : Fin m) (p : K) : Test n m w :=
  ⟨checkQ y p,s.addr (c.X 0) (c.color y),
    fun a r => decide (r = phase (c.color y) p ↔ a ≠ 2)⟩

def boxRule (x : Fin n) (y : Fin m) (p : K) : Test n m w :=
  ⟨checkQ y p,s.addr x (c.color y),pair_ok c x y p⟩

def rows : List (Test n m w) :=
  (List.finRange n).flatMap fun x =>
    (List.finRange 2).flatMap fun p =>
      ((List.finRange 3).filter (live c x)).map fun j => rowRule c s x p j

def cal : List (Test n m w) :=
  (List.finRange m).flatMap fun y =>
    (List.finRange 2).map fun p => calRule c s y p

def boxes : List (Test n m w) :=
  c.samples.flatMap fun xy =>
    (List.finRange 2).map fun p => boxRule c s xy.1 xy.2 p

def rules := rows c s ++ cal c s ++ boxes c s

def spec := Rule.spec idxA (Equiv.refl (Fin w)) (rules c s)

def game : CGame := (spec c s).game

theorem has_row (x : Fin n) (p : K) (j : J) (e : live c x j = true) :
    rowRule c s x p j ∈ rules c s := by
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨x,by simp,List.mem_flatMap.mpr ⟨p,by simp,
    List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨by simp,e⟩,rfl⟩⟩⟩

theorem has_cal (y : Fin m) (p : K) : calRule c s y p ∈ rules c s := by
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨y,by simp,List.mem_map.mpr ⟨p,by simp,rfl⟩⟩

theorem has_box (x : Fin n) (y : Fin m) (p : K) (e : y ∈ c.choices x) :
    boxRule c s x y p ∈ rules c s := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨(x,y),(c.sampled x y).mpr e,
    List.mem_map.mpr ⟨p,by simp,rfl⟩⟩

theorem pos : 0 < (spec c s).pairs.length := by
  have t := has_cal c s (c.Y 0) 0
  have k : (calRule c s (c.Y 0) 0).accept 2 (phase (c.color (c.Y 0)) 0) = false := by
    simp [calRule]
  exact List.length_pos_of_mem (Rule.fails idxA (Equiv.refl _) (rules c s) t k).1

theorem row_mass : (rows c s).length ≤ n*6 := by
  trans (List.finRange n).length * 6
  · apply flat_bound
    intro x
    trans (List.finRange 2).length * 3
    · apply flat_bound
      intro p
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · simp
  · simp

theorem mass : (spec c s).pairs.length ≤ n*6 + m*2 + c.samples.length*2 := by
  apply (Rule.mass _ _ _).trans
  rw [rules,List.length_append,List.length_append]
  apply Nat.add_le_add
  · apply Nat.add_le_add (row_mass c s)
    trans (List.finRange m).length * 2
    · apply flat_bound
      intro y
      simp
    · simp
  · apply flat_bound
    intro xy
    simp

#print axioms has_box
#print axioms pos
#print axioms mass

end MIPStar.Connes.Wire
