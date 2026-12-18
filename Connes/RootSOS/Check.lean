module

public import Connes.RootSOS.Words
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod

@[expose] public section
/-! KAZHDAN.md §2. A small checker for witnesses in natural numbers. The only
operations on the data are projections, arithmetic, and the word code in Words.
No assumption is made about the correctness of the witness generator. -/

namespace MIPStar.Connes.RootSOS

/-- Test indices from zero up to an exclusive bound. -/
def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem every_iff {f : ℕ → Bool} {n : ℕ} :
    every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,e⟩ i hi
      by_cases t : i = n
      · rwa [t]
      · exact e i (by omega)
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

/-- Separate consecutive chunks of a numerical check for kernel replay. -/
def part (f : ℕ → Bool) (i n : ℕ) : Bool := every (fun j => f (i+j)) n

theorem join {f : ℕ → Bool} {i n m : ℕ}
    (h : part f i n = true) (k : part f (i+n) m = true) :
    part f i (n+m) = true := by
  unfold part at *
  rw [every_iff] at *
  intro j hj
  by_cases t : j < n
  · exact h j t
  · simpa only [show i + n + (j - n) = i + j by omega] using k (j-n) (by omega)

theorem done {f : ℕ → Bool} {n : ℕ}
    (h : part f 0 n = true) : ∀ i : Fin n, f i.val = true := by
  intro i
  simpa only [zero_add] using every_iff.mp h i.val i.isLt

/-- Sum a function on the initial segment, using primitive recursion. -/
def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

theorem tally_eq (f : ℕ → ℕ) (n : ℕ) :
    tally f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally, ih, Fin.sum_univ_castSucc]
    rfl

/-- Decode a word of length at most four stored least significant letter first.
Zero terminates a string. Codes 1 through 12 stand for signed letters. -/
def readWord (v : ℕ) : ℕ → Word
  | 0 => []
  | n+1 => if v == 0 then [] else (v % 16 - 1) :: readWord (v >>> 4) n

/-- Input to the checker, with methods for random access. The 121st vector
is the identity. The 120 square-root rows have 120 entries apiece. -/
structure Witness where
  basis : ℕ → Word
  cell : ℕ → ℕ → ℕ
  rootRow : ℕ → ℕ
  budget : ℕ → ℕ

namespace Witness

abbrev Idx := Fin 121
abbrev Core := Fin 120
abbrev Site := Idx × Idx

/-- Offset for the two signed 30-bit integers stored in each cell. -/
def shift : ℕ := 536870912

variable (A : Witness)

/-- C plus the fixed offset, where C is the augmented residual form. -/
def raw (i j : ℕ) := A.cell i j % 1073741824

/-- A potential, likewise offset, that telescopes along a permutation. -/
def potential (i j : ℕ) := (A.cell i j >>> 30) % 1073741824

def targetI (i j : ℕ) := (A.cell i j >>> 60) % 128 % 121
def targetJ (i j : ℕ) := (A.cell i j >>> 67) % 128 % 121
def sourceI (i j : ℕ) := (A.cell i j >>> 74) % 128 % 121
def sourceJ (i j : ℕ) := (A.cell i j >>> 81) % 128 % 121

/-- Label for the representative used at this cell. -/
def label (i j : ℕ) := (A.cell i j >>> 88) % 65536

/-- Number of signed-law insertions, at most three. -/
def count (i j : ℕ) := (A.cell i j >>> 104) % 4

/-- Path code in the format of `walk`. -/
def path (i j : ℕ) := A.cell i j >>> 106

/-- Integer coefficient for the residual before collection. -/
def coeff (i j : ℕ) : ℤ := (A.raw i j : ℤ) - shift

/-- The word in the (i,j) entry of an orbit Gram matrix. -/
def product (i j : ℕ) := red (rev (A.basis i) ++ A.basis j)

/-- Local correctness of a permutation, potential difference, representative and path.
Zero cells still participate in the permutation but need no word proof. -/
def cellCheck (i j : ℕ) : Bool :=
  let a := A.targetI i j
  let b := A.targetJ i j
  A.raw i j == A.raw j i &&
    A.sourceI a b == i && A.sourceJ a b == j &&
    A.potential i j + shift == A.raw i j + A.potential a b &&
    A.label i j == A.label a b &&
    (A.raw i j == shift ||
      walk (A.product i j) (A.path i j) (A.count i j) == readWord (A.label i j) 4)

/-- Cost paid by a single coefficient. -/
def weight (i j : ℕ) := (A.coeff i j).natAbs * A.count i j

/-- Each row sums to zero and carries an exact transport cost. -/
def rowCheck (i : ℕ) : Bool :=
  every (A.cellCheck i) 121 &&
    tally (A.raw i) 121 == 121 * shift &&
    tally (A.weight i) 121 == A.budget i

/-- Added rank-one part recovers the Laplacian square. -/
def liftD (i j : ℕ) : ℕ := if i < 12 ∧ j < 12 then 2000000 else 0

/-- The six positive letters give the sum of squared displacements. -/
def liftE (i j : ℕ) : ℕ := if i = j ∧ i < 6 then 538000 else 0

/-- The original 120 by 120 Gram matrix on the augmentation ideal. -/
def gram (i j : ℕ) : ℝ := (A.coeff i j : ℝ) + liftD i j - liftE i j

/-- Offset and allowed entrywise error. The diagonal margin is 120 times this. -/
def bias : ℕ := 67108864

/-- Scale for the square of the integer factor, namely 16384 squared. -/
def scale : ℕ := 268435456

/-- Unsigned 27-bit digits of a witness row. -/
def digit (a k : ℕ) := (a >>> (27 * k)) % 134217728

def rootSum (i : ℕ) := tally (digit (A.rootRow i)) 120

def rootDot (i j : ℕ) :=
  tally (fun k => digit (A.rootRow i) k * digit (A.rootRow j) k) 120

/-- Rational square root witness, represented before dividing by 16384. -/
def root (i k : ℕ) : ℝ := (digit (A.rootRow i) k : ℝ) - bias

/-- Unsigned arithmetic for the uniform entrywise bound
`|H Hᵀ + 120*bias I - scale*G| ≤ bias`. -/
def boundCheck (i j : ℕ) : Bool :=
  let p := A.rootDot i j + 120 * bias * bias + (shift + liftE i j) * scale +
    (if i = j then 120 * bias else 0)
  let q := (A.rootSum i + A.rootSum j) * bias + (A.raw i j + liftD i j) * scale
  Nat.ble p (q + bias) && Nat.ble q (p + bias)

/-- Entrywise bound for one row of the integer square root product. -/
def factorCheck (i : ℕ) : Bool := every (A.boundCheck i) 120

end Witness
end MIPStar.Connes.RootSOS
