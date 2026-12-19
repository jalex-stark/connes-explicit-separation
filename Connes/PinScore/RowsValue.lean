import Connes.PinScore.RowsOnly

/-! The value comparisons by restriction and extension work for both models. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {X Y Z A B : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
    (G : Game X Y A B) (f : Z → X)

namespace RowsOnly

variable [Nonempty Z] (h : RowsOnly G f)
include h

theorem q_le : (trim G f).qValue ≤ G.qValue := by
  apply Game.qValue_le _ G.qValue_nonneg
  intro ι κ _ _ _ _ S
  let T : QStrategy X Y A B ι κ :=
    ⟨S.ψ,S.norm_ψ,fun x => S.alice (Function.invFun f x),S.bob⟩
  refine (win G f h (p:=T.corr) (q:=S.corr) ?_).trans_le (G.le_qValue T)
  intro z y a b
  simp only [QStrategy.corr,T,Function.leftInverse_invFun h.inj z]

theorem co_eq : (trim G f).coValue = G.coValue := by
  apply le_antisymm
  · apply Game.coValue_le _ G.coValue_nonneg
    intro H _ _ _ S
    let T : CoStrategy X Y A B H :=
      ⟨S.ψ,S.norm_ψ,fun x => S.alice (Function.invFun f x),S.bob,
        fun _ _ => S.alice_pos _ _,S.bob_pos,fun _ => S.alice_sum _,S.bob_sum,
        fun _ _ _ _ => S.comm _ _ _ _⟩
    refine (win G f h (p:=T.corr) (q:=S.corr) ?_).trans_le (G.le_coValue T)
    intro z y a b
    simp only [CoStrategy.corr,T,Function.leftInverse_invFun h.inj z]
  · apply Game.coValue_le _ (Game.coValue_nonneg _)
    intro H _ _ _ S
    let T : CoStrategy Z Y A B H :=
      ⟨S.ψ,S.norm_ψ,fun z => S.alice (f z),S.bob,fun _ _ => S.alice_pos _ _,
        S.bob_pos,fun _ => S.alice_sum _,S.bob_sum,fun _ _ _ _ => S.comm _ _ _ _⟩
    exact (win G f h (p:=S.corr) (q:=T.corr) (fun _ _ _ _ => rfl)).symm.trans_le
      ((trim G f).le_coValue T)
end RowsOnly

#print axioms RowsOnly.q_le
#print axioms RowsOnly.co_eq
end MIPStar.Connes.PinScore
