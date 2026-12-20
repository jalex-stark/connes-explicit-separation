import Connes.Dinur.Slots
import Connes.FiniteSpec

/-! The two original sets of questions plus 56 split gates on each side.
The tests on the new questions use only comparisons of local summaries. -/
namespace MIPStar.Connes.Dinur.Ticket
open Square Win Fold65
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev T := Fin 56
abbrev X := Fin 65 ⊕ T
abbrev Y := Fin 45 ⊕ T

def gate (t : T) := gates.get ⟨t.val,by rw [gate_count]; exact t.isLt⟩
def row (t : T) := (gate t).1
def col (t : T) := (gate t).2

theorem mem_gates (x : Fin 65) (j : J) : (x,j) ∈ gates ↔ splitPair x j = true := by
  simp [gates]

theorem relevant (t : T) : splitPair (row t) (col t) = true :=
  (mem_gates _ _).mp (List.get_mem _ _)

theorem recover (x : Fin 65) (j : J) (h : splitPair x j = true) :
    ∃ t : T, row t = x ∧ col t = j := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem_gates x j).mpr h)
  refine ⟨⟨i.val,by rw [←gate_count]; exact i.isLt⟩,?_⟩
  exact Prod.mk.inj hi

theorem not_magic : ∀ x j, splitPair x j = true → table.row x = none := by decide +kernel

def boxBit (a : I) := sign a 1

/-- In the third comparison the side is always tested. On the active
side the signs must agree after accounting for the original slot flip. -/
def release (t : T) (y : Fin 45) (p : K) (s : Bool) (isBob : Bool) : K × Bool :=
  (p, match table.slot (row t) (col t) p with
    | none => false
    | some (z,f) => if y = z then s ^^ (isBob && f) else false)

def patch (t : T) (y : Fin 45) (a b : I) :=
  release t y (side none a) (boxBit a) false ==
  release t y (side (table.col y) b) (boxBit b) true

def check : X → Y → I → I → Bool
  | .inl x, .inl y, a,b =>
      if sampled x y then true else table.check x y a b
  | .inl x, .inr t, a,b =>
      if x = row t then sign a (col t) == boxBit b else true
  | .inr t, .inr u, a,b =>
      if t = u then boxBit a == boxBit b else true
  | .inr t, .inl y, a,b =>
      if col t = table.color y then patch t y a b else true

def spec : FiniteSpec (65+56) (45+56) 4 4 X Y where
  x := finSumFinEquiv
  y := finSumFinEquiv
  pairs := (((List.finRange (65+56)) ×ˢ (List.finRange (45+56)))).map
      (fun v => (finSumFinEquiv.symm v.1,finSumFinEquiv.symm v.2))
  test := check

theorem pair_mem (x : X) (y : Y) : (x,y) ∈ spec.pairs := by
  exact List.mem_map.mpr ⟨(finSumFinEquiv x,finSumFinEquiv y),
    List.mem_product.mpr ⟨by simp,by simp⟩,by simp⟩

theorem mass : spec.pairs.length = 12221 := by
  simp only [spec,List.length_map,List.length_product,List.length_finRange]

theorem weight (x : Fin (65+56)) (y : Fin (45+56)) : spec.played.w x y = 1 := by
  rw [FiniteSpec.weight]
  have eq : spec.pairs.map spec.encode =
      ((List.finRange (65+56)) ×ˢ (List.finRange (45+56))) := by
    simp [spec,FiniteSpec.encode,List.map_map,Function.comp_def]
  rw [eq]
  have nd := (List.nodup_finRange (65+56)).product (List.nodup_finRange (45+56))
  have mem : (x,y) ∈ ((List.finRange (65+56)) ×ˢ (List.finRange (45+56))) := by simp
  rw [List.count_eq_one_of_mem nd mem,Nat.cast_one]

/-- An answer of the new Alice question supplies the old sign by projection. -/
theorem patch_ok (t : T) (y : Fin 45) (h : col t = table.color y)
    (a b i : I) (hp : patch t y a b = true) (hi : sign i (col t) = boxBit a) :
    table.check (row t) y i b = true := by
  have e := beq_iff_eq.mp hp
  have hs : side none a = side (table.col y) b := congrArg Prod.fst e
  unfold Board.check
  rw [not_magic _ _ (relevant t),← h]
  dsimp
  change release _ _ _ _ _ = release _ _ _ _ _ at e
  rw [hs,release,release] at e
  cases hh : table.slot (row t) (col t) (side (table.col y) b) with
  | none => rfl
  | some u =>
    rcases u with ⟨z,f⟩
    by_cases hy : y = z
    · subst z
      simp [hh] at e
      simp only [decide_eq_true_eq,hi,e,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
      exact Or.inr rfl
    · simp [hy]

#print axioms recover
#print axioms weight
#print axioms patch_ok
end MIPStar.Connes.Dinur.Ticket
