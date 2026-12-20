import Connes.GapFormal.DecodeOrder

/-! costrank.tex. The first two ranks and their elementary inequalities. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Nontrivial A]


/-- First position in a nonempty ranked alphabet (sec:directions). -/
def one (A : Type) [Fintype A] [Nontrivial A] : Rank A :=
  ⟨0,Fintype.card_pos⟩
/-- Second position when the alphabet has at least two entries (sec:directions). -/
def two (A : Type) [Fintype A] [Nontrivial A] : Rank A :=
  ⟨1,Fintype.one_lt_card_iff_nontrivial.mpr inferInstance⟩

/-- The first position precedes the second (sec:directions). -/
lemma before (A : Type) [Fintype A] [Nontrivial A] : one A < two A :=
  show (0:ℕ) < 1 by decide

/-- The first rank precedes or equals any rank (sec:directions). -/
lemma first_le (i : Rank A) : one A ≤ i := Nat.zero_le _

/-- The second rank precedes or equals every rank except the first (sec:directions). -/
lemma second_le {i : Rank A} (h : i ≠ one A) : two A ≤ i := by
  have k : i.val ≠ 0 := fun w => h (Fin.ext w)
  exact Nat.one_le_iff_ne_zero.mpr k

variable (u : A → ℝ)

/-- A selected entry of maximum weight (sec:directions). -/
def champion := order u (one A)
/-- A selected maximum among the remaining entries (sec:directions). -/
def runner := order u (two A)

/-- The two selected entries are distinct (sec:directions). -/
lemma ranked : champion u ≠ runner u :=
  fun k => (before A).ne ((order u).injective k)

/-- The leading weight dominates every entry (sec:directions). -/
lemma peak (i : A) : u i ≤ down u (one A) := by
  obtain ⟨j,rfl⟩ := (order u).surjective i
  exact desc u (first_le j)

/-- The second weight dominates every entry other than the selected maximum (sec:directions). -/
lemma next_peak {i : A} (h : i ≠ champion u) : u i ≤ down u (two A) := by
  obtain ⟨j,rfl⟩ := (order u).surjective i
  exact desc u (second_le (fun w => h (congrArg (order u) w)))

/-- Two distinct entries above a threshold force the second weight above it (sec:directions). -/
lemma two_peak {r : ℝ} {i j : A} (h : i ≠ j) (a : r ≤ u i) (b : r ≤ u j) :
    r ≤ down u (two A) := by
  by_cases v : i = champion u
  · exact b.trans (next_peak u (fun w => h (v.trans w.symm)))
  exact a.trans (next_peak u v)

omit [Nontrivial A] in
/-- Two distinct nonnegative entries sum to at most the full sum (sec:directions). -/
lemma pair_le (f : A → ℝ) (p : ∀ i, 0 ≤ f i) {i j : A} (h : i ≠ j) :
    f i + f j ≤ ∑ a, f a := by
  have e := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset A))
    (f:=f) (fun x _ _ => p x)
  simpa only [sum_pair h] using e

#print axioms two_peak
#print axioms pair_le
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
