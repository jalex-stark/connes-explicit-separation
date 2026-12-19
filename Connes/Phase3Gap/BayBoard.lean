import Connes.Phase3Gap.BranchCodec
import Connes.Phase3Gap.BranchBits
import Connes.Phase3Small.Fletch

/-! A retained row may also report only its first sign on one branch.
The second sign must be represented by another row on a fixed column. -/
namespace MIPStar.Connes.Phase3Gap.Bay
open Square Weft Win
variable {n m : ℕ}
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

structure Rule (n m : ℕ) where
  fst : J
  snd : J
  left : Fin m
  right : Fin m
  i : J
  j : J
  row : Fin n
  bit : J
  extra : Option (Fin m × Fin n)

abbrev Code (n m : ℕ) := Fin n → Option (Rule n m)
variable (c : Play n m) (s : Code n m)

def report (x : Fin n) (a a' : I) : Prop :=
  match s x with
  | none => a = a'
  | some z => sign a z.fst = sign a' z.fst ∧
    (sign a z.fst = true → sign a z.snd = sign a' z.snd)

instance (x : Fin n) (a a' : I) : Decidable (report s x a a') := by
  unfold report
  cases s x <;> dsimp <;> infer_instance

def play : Play n m where
  choices := c.choices
  check x y a b := match s x with
    | none => c.check x y a b
    | some z => if y ∈ c.choices x then
        (decide (y = z.right) && !sign a z.fst) || c.check x y a b
      else true

theorem good (h : Double.Good c) : Double.Good (play c s) := by
  obtain ⟨E,_,_,_,S,hs⟩ := h
  refine ⟨E,inferInstance,inferInstance,inferInstance,S,?_⟩
  rintro x (y|i) a b e
  swap
  · exact hs x (.inr i) a b e
  apply hs
  change c.check x y a b = false
  change (play c s).check x y a b = false at e
  simp only [play] at e
  split at e
  · exact e
  · split at e
    · exact (Bool.or_eq_false_iff.mp e).2
    · contradiction

def agrees (x : Fin n) (y : Fin m) (u v : J) : Prop :=
  ∀ a b, (play c s).check x y a b = true → sign a u = sign b v

instance (x : Fin n) (y : Fin m) (u v : J) : Decidable (agrees c s x y u v) := by
  unfold agrees
  infer_instance

def side (x w : Fin n) (y : Fin m) (f : J) (p : Bool) : Prop :=
  y ∈ c.choices x ∧ y ∈ c.choices w ∧ agrees c s w y 2 0 ∧
  (∀ a b, (play c s).check x y a b = true → sign b 0 = p → sign a f = sign b 1)

instance (x w : Fin n) (y : Fin m) (f : J) (p : Bool) : Decidable (side c s x w y f p) := by
  unfold side
  infer_instance

def anchor (x : Fin n) (z : Rule n m) : Prop :=
  match z.extra with
  | none => agrees c s x z.left z.fst z.i
  | some (y,w) => side c s x w z.left z.fst true ∧ side c s x w y z.fst false

instance (x : Fin n) (z : Rule n m) : Decidable (anchor c s x z) := by
  unfold anchor
  cases z.extra with
  | none => dsimp; infer_instance
  | some r => rcases r with ⟨y,w⟩; dsimp; infer_instance

def fits (x : Fin n) (z : Rule n m) : Prop :=
  z.fst ≠ z.snd ∧ z.left ∈ c.choices x ∧ z.right ∈ c.choices x ∧
  z.right ∈ c.choices z.row ∧ anchor c s x z ∧
  agrees c s z.row z.right z.bit z.j ∧
  (∀ a b, c.check x z.right a b = decide (sign a z.snd = sign b z.j)) ∧
  (c.choices x).all (fun y => decide (y ≠ z.right → ∀ a a' b,
    sign a z.fst = sign a' z.fst → c.check x y a b = c.check x y a' b)) = true

instance (x : Fin n) (z : Rule n m) : Decidable (fits c s x z) := by
  unfold fits
  infer_instance

def valid : Prop := ∀ x, match s x with
  | none => True
  | some z => fits c s x z

instance : Decidable (valid c s) := by
  letI (x : Fin n) : Decidable (match s x with | none => True | some z => fits c s x z) := by
    cases s x <;> dsimp <;> infer_instance
  unfold valid
  infer_instance

theorem fit (h : valid c s) {x : Fin n} {z : Rule n m} (e : s x = some z) : fits c s x z := by
  simpa only [e] using h x

theorem outside (h : valid c s) {x : Fin n} {z : Rule n m} (e : s x = some z)
    {y : Fin m} (w : y ∈ c.choices x) (d : y ≠ z.right)
    {a a' : I} (b : I) (ha : sign a z.fst = sign a' z.fst) :
    c.check x y a b = c.check x y a' b :=
  (of_decide_eq_true (List.all_eq_true.mp (fit c s h e).2.2.2.2.2.2.2 y w)) d a a' b ha

theorem same (h : valid c s) (x : Fin n) (y : Fin m) (a a' b : I) (r : report s x a a') :
    (play c s).check x y a' b = (play c s).check x y a b := by
  unfold report at r
  simp only [play]
  cases e : s x with
  | none =>
    simp only [e] at r
    rw [r]
  | some z =>
    simp only [e] at r
    obtain ⟨u,v⟩ := r
    by_cases hw : y ∈ c.choices x
    · by_cases d : y = z.right
      · subst y
        have q := (fit c s h e).2.2.2.2.2.2.1
        simp only [if_pos hw,decide_true,Bool.true_and,← u,q]
        cases k : sign a z.fst
        · simp
        · rw [v k]
      · simp only [if_pos hw,← u,outside c s h e hw d b u]
    · simp [hw]

theorem compatible {R : Bundle.Relation m} (h : valid c s)
    (f : ∀ x y a b b', R y b b' → c.check x y a b' = c.check x y a b) :
    Bundle.Compatible (play c s) (report s) R := by
  intro x y a a' b b' p q
  rw [same c s h x y a a' b' p]
  simp only [play,f x y a b b' q]

#print axioms good
#print axioms same
#print axioms compatible
end MIPStar.Connes.Phase3Gap.Bay
