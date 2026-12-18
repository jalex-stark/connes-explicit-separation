module

public import Connes.Weft.Interface

@[expose] public section
/-! Transfer two-color rows to Bob. Each compared sign has a left representative.
Only the original supported pairs of unmoved rows and the new pin pairs are tested. -/
namespace MIPStar.Connes.Weft

open Square Win
variable {l t n m : ℕ}

structure Face (l : ℕ) where
  axis : J
  index : Fin l

structure MyRow (n l : ℕ) where
  old : Fin n
  first : Face l
  last : Face l

structure Layout (n l t : ℕ) where
  origin : Fin l → Fin n
  moved : Fin t → MyRow n l
  restore : Fin n → Fin l ⊕ Fin t

namespace Face
def test (f : Face l) (x : Fin l) (a b : I) : Bool :=
  decide (x = f.index → sign a f.axis = sign b f.axis)

def Match (f : Face l) (c : Board n m) (x y : Fin n) : Prop :=
  c.row y = none ∧ ∀ p, (c.slot x f.axis p).isSome ∧
    c.slot x f.axis p = c.slot y f.axis p

instance (f : Face l) (c : Board n m) (x y : Fin n) : Decidable (f.Match c x y) := by
  unfold Match
  infer_instance
end Face

namespace MyRow
def test (r : MyRow n l) (x : Fin l) (a b : I) : Bool :=
  r.first.test x a b && r.last.test x a b

def Valid (r : MyRow n l) (c : Board n m) (u : Fin l → Fin n) : Prop :=
  c.row r.old = none ∧ r.first.axis ≠ r.last.axis ∧
  r.first.Match c r.old (u r.first.index) ∧ r.last.Match c r.old (u r.last.index) ∧
  ∀ j p, (c.slot r.old j p).isSome → j = r.first.axis ∨ j = r.last.axis

instance (r : MyRow n l) (c : Board n m) (u : Fin l → Fin n) : Decidable (r.Valid c u) := by
  unfold Valid
  infer_instance
end MyRow

namespace Layout
variable (s : Layout n l t) (c : Board n m)

def source : Fin l ⊕ Fin t → Fin n := Sum.elim s.origin fun i => (s.moved i).old

structure Valid : Prop where
  covers : ∀ x, s.source (s.restore x) = x
  rows : ∀ i, (s.moved i).Valid c s.origin

def uses (x : Fin l) (i : Fin t) : Bool :=
  (x == (s.moved i).first.index) || (x == (s.moved i).last.index)

def choices (x : Fin l) : List (Fin (m+t)) :=
  ((c.choices (s.origin x)).map (Fin.castAdd t)) ++
    (((List.finRange t).filter (s.uses x)).map (Fin.natAdd m))

def check (x : Fin l) (y : Fin (m+t)) (a b : I) : Bool :=
  Sum.elim (fun v => if v ∈ c.choices (s.origin x) then c.check (s.origin x) v a b
                     else true)
    (fun i => (s.moved i).test x a b) (finSumFinEquiv.symm y)

def board : Play l (m+t) := ⟨s.choices c,s.check c⟩

theorem known (x : Fin l) (v : Fin m) (h : v ∈ c.choices (s.origin x)) :
    Fin.castAdd t v ∈ (s.board c).choices x :=
  List.mem_append.mpr (.inl (List.mem_map_of_mem h))

theorem used (x : Fin l) (i : Fin t) (h : s.uses x i) :
    Fin.natAdd m i ∈ (s.board c).choices x :=
  List.mem_append.mpr (.inr (List.mem_map_of_mem (List.mem_filter.mpr ⟨by simp,h⟩)))

theorem compare (x : Fin l) (v : Fin m) (h : v ∈ c.choices (s.origin x)) (a b : I) :
    (s.board c).check x (Fin.castAdd t v) a b = c.check (s.origin x) v a b := by
  change s.check c x (finSumFinEquiv (.inl v)) a b = _
  simp only [check,Equiv.symm_apply_apply,Sum.elim_inl,ite_eq_left h]

theorem sent (x : Fin l) (i : Fin t) (a b : I) :
    (s.board c).check x (Fin.natAdd m i) a b = (s.moved i).test x a b := by
  change s.check c x (finSumFinEquiv (.inr i)) a b = _
  simp only [check,Equiv.symm_apply_apply,Sum.elim_inr]

end Layout
end MIPStar.Connes.Weft
