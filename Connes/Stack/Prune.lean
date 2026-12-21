import Connes.Stack.Column
import Connes.Cover.Interface
import Connes.GyzInterface
import Connes.Stack.Expansion

/-! FINITE2 §5. Prune the stacked tuple by the finite ALT lemma and
split its identity block into rank-one pieces. Normalize the total edit
by d, keeping the gap on each nonzero corner with denominator m. -/

namespace MIPStar.Connes.Stack

open AltPort Matrix Finset Cover
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ}

set_option exponentiation.threshold 1024

theorem partition_pos [NeZero m] {v : Fin h → UnitaryMatrix m} {c : ℝ}
    (P : MatrixScalarGapPartition v c) : 0 < P.n := by
  by_contra! hp
  have ht := P.sum_one
  letI : IsEmpty (Fin P.n) := ⟨fun i => by have := i.isLt; omega⟩
  rw [sum_of_isEmpty] at ht
  exact zero_ne_one ht

#print axioms partition_pos

end MIPStar.Connes.Stack
