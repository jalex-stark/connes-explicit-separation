import Connes.GapFormal.BinaryCode
import Connes.GapFormal.Stage

/-! Dinur/paper/balanced.tex, thm:subpower, and segment.tex.
Use the low-level guarantee for arbitrary trials, including extra data tests. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgeJoin BridgePath BridgeFiber
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {X Y A B C : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {b h j r q : ℕ} {a : X → ℕ} {d : Y → ℕ}
    (P : Side X b h r a) (Q : Side Y b j q d) (T : Trial X Y A B C) {v : ℝ}

/-- The only remaining soundness goal after the uniform affine reduction (thm:subpower). -/
def Prices (b h j r q : ℕ) (a : X → ℕ) (d : Y → ℕ) (T : Trial X Y A B C) (v : ℝ) :=
  ∀ s, Guarantee A B (Side.coeff b h a) (Side.coeff b j d) (Side.joint b b h j r q a d)
    T.bad T.extra s → s ≤ v

/-- Finite strategies, including arbitrary joint measurements on whole lists (thm:subpower). -/
theorem side_qValue (hv : 0 ≤ v) (price : Prices b h j r q a d T v) :
    (powered P.code Q.code T).qValue ≤ v := by
  refine Game.qValue_le _ hv ?_
  intro ι κ _ _ _ _ S
  have h₀ := strategy_guarantee P.code Q.code T S
  rw [P.coeff_eq,Q.coeff_eq,P.charge_eq] at h₀
  exact price _ h₀

include P Q in
/-- With vacuous extra tests the resulting game can be used again (thm:subpower). -/
theorem side_stage (hv : 0 ≤ v) (hm : Mirrors (cell T))
    (hex : ∀ x y a b, T.extra x y a b = true)
    (price : Prices b h j r q a d T v) : Stage b v := by
  refine ⟨Seed (ZMod 2) (Bits b) (Bits r) → Seed (ZMod 2) (Bits b) (Bits q) → A,
    Seed (ZMod 2) (Bits b) (Bits q) → Seed (ZMod 2) (Bits b) (Bits r) → B,
    inferInstance,inferInstance,inferInstance,inferInstance,T.win P.code.decode Q.code.decode,
    inspection_comparison T hex _ _,inspection_mirrors T hm _ _,?_⟩
  exact side_qValue P Q T hv price

include P Q in
/-- Arbitrary extra tests are allowed at the final step (thm:subpower). -/
theorem side_finish (hv : 0 ≤ v) (hm : Mirrors (cell T))
    (price : Prices b h j r q a d T v) : Bound b v :=
  finish (T.win P.code.decode Q.code.decode)
    (inspection_mirrors T hm _ _) (side_qValue P Q T hv price)

#print axioms side_qValue
#print axioms side_stage
#print axioms side_finish
end MIPStar.GapFormal.Affine
