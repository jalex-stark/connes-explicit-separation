import Connes.PinBalance.Restrict

/-! Both player measurements may be extended arbitrarily away from the support. -/
namespace MIPStar.Connes.PinBalance

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open PinScore

variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (G : Game X Y Bit Bit) (f : Z → X) (g : W → Y)

namespace Support

variable [Nonempty Z] [Nonempty W] (h : Support G f g)
include h

theorem q_le : (trim G f g).qValue ≤ G.qValue := by
  apply Game.qValue_le _ G.qValue_nonneg
  intro ι κ _ _ _ _ S
  let T : QStrategy X Y Bit Bit ι κ :=
    ⟨S.ψ,S.norm_ψ,fun x => S.alice (Function.invFun f x),
      fun y => S.bob (Function.invFun g y)⟩
  refine (win G f g h (p:=T.corr) (q:=S.corr) ?_).trans_le (G.le_qValue T)
  intro z w a b
  simp only [QStrategy.corr,T,Function.leftInverse_invFun h.first z,
    Function.leftInverse_invFun h.second w]

theorem co_eq : (trim G f g).coValue = G.coValue := by
  apply le_antisymm
  · apply Game.coValue_le _ G.coValue_nonneg
    intro H _ _ _ S
    let T : CoStrategy X Y Bit Bit H :=
      ⟨S.ψ,S.norm_ψ,fun x => S.alice (Function.invFun f x),
        fun y => S.bob (Function.invFun g y),fun _ _ => S.alice_pos _ _,
        fun _ _ => S.bob_pos _ _,fun _ => S.alice_sum _,fun _ => S.bob_sum _,
        fun _ _ _ _ => S.comm _ _ _ _⟩
    refine (win G f g h (p:=T.corr) (q:=S.corr) ?_).trans_le (G.le_coValue T)
    intro z w a b
    simp only [CoStrategy.corr,T,Function.leftInverse_invFun h.first z,
      Function.leftInverse_invFun h.second w]
  · apply Game.coValue_le _ (Game.coValue_nonneg _)
    intro H _ _ _ S
    let T : CoStrategy Z W Bit Bit H :=
      ⟨S.ψ,S.norm_ψ,fun z => S.alice (f z),fun w => S.bob (g w),
        fun _ _ => S.alice_pos _ _,fun _ _ => S.bob_pos _ _,fun _ => S.alice_sum _,
        fun _ => S.bob_sum _,fun _ _ _ _ => S.comm _ _ _ _⟩
    exact (win G f g h (p:=S.corr) (q:=T.corr) (fun _ _ _ _ => rfl)).symm.trans_le
      ((trim G f g).le_coValue T)
end Support

#print axioms Support.q_le
#print axioms Support.co_eq
end MIPStar.Connes.PinBalance
