import Connes.ThinRepeat.Commuting
import Deprecated.Connes.ThinRepeat.Quantum

/-! Declarations formerly in `Connes.ThinRepeat.Commuting` that no main theorem uses. -/

/-! Local input-dependent relabelling of a commuting strategy. The grouping argument follows FiniteGrouping.lean. -/
namespace MIPStar.Connes.ThinRepeat

open Matrix
open scoped Kronecker ComplexOrder InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

variable {X Y A B U V I J : Type}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype U] [Fintype V] [Fintype I] [Fintype J]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq I] [DecidableEq J]
  (S : CoStrategy X Y A B H) (l : U → X) (r : V → Y)
  (f : U → A → I) (g : V → B → J)

/-- Accepted mass. The fibre sum is the commuting analogue of Rep.accept_relabelStrat. -/
theorem cmap_accept (u : U) (v : V) (w : I → J → Bool) :
    (∑ i, ∑ j, if w i j then (cmap S l r f g).corr u v i j else 0) =
      ∑ a, ∑ b, if w (f u a) (g v b) then S.corr (l u) (r v) a b else 0 := by
  simp_rw [cmap_corr]
  have h1 (i : I) (j : J) :
      (if w i j then ∑ a ∈ Finset.univ.filter (fun a => f u a = i),
          ∑ b ∈ Finset.univ.filter (fun b => g v b = j), S.corr (l u) (r v) a b else 0) =
        ∑ a ∈ Finset.univ.filter (fun a => f u a = i),
          ∑ b ∈ Finset.univ.filter (fun b => g v b = j),
            if w (f u a) (g v b) then S.corr (l u) (r v) a b else 0 := by
    split_ifs with hw
    · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      rw [(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2,if_pos hw]
    · symm
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      rw [(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2,if_neg hw]
  simp_rw [h1]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  simp only [Finset.sum_fiberwise]

end

#print axioms cmap_accept
end MIPStar.Connes.ThinRepeat
