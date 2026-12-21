import Connes.WirePlay
import Deprecated.Connes.WireGame
import Deprecated.Connes.TritTest
import Deprecated.Connes.SquarePrecision

/-! Declarations formerly in `Connes.WirePlay` that no main theorem uses. -/

/-! WIRE §3. Extract one projection per binary answer. The dilation
gives a single rectangular state throughout. -/
namespace MIPStar.Connes.Wire

open Square Matrix AltPort Crown Trit
noncomputable section

variable {n m w d k a b : ℕ} {c : Board n m} {s : Plan n w}
  {T : Rect d k} {δ : ℝ}

theorem from_loss {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QStrategy (Fin ((n+m)*2)) (Fin w) J K ι κ)
    (hw : (spec c s).pairs.length ≤ 2^b)
    (h : 1-(spec c s).played.winProb S.corr ≤ tiny (a*2+b)) :
    ∃ (d k : ℕ) (T : Rect d k), size T = 1 ∧ Nonempty (Play c s T (tiny a)) := by
  obtain ⟨d,k,T,P,Q,ht,e⟩ := rectangle S
  refine ⟨d,k,T,ht,⟨⟨fun x => P ((spec c s).x x),fun y => Q ((spec c s).y y),
    (tiny_pos _).le,?_⟩⟩⟩
  intro r u i j t
  obtain ⟨v,f⟩ := Rule.fails idxA (Equiv.refl _) (rules c s) u t
  apply to_amplitude (w := b) (rectHSNorm_nonneg _ _)
  apply (e _ _ i j).le.trans
  apply ((spec c s).event S.corr_isProb v f).trans
  refine mul_le_mul ?_ h (sub_nonneg.mpr ((spec c s).played.winProb_le_one S.corr_isProb))
    (by positivity)
  exact_mod_cast hw

namespace Play
variable (t : Play c s T δ)

#print axioms from_loss

end Play
end
end MIPStar.Connes.Wire
