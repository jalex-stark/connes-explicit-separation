import Deprecated.Connes.PinBalance.Ledger
import Deprecated.Connes.PinSide.Calibration

/-! One expression for the row vector in either orientation. -/
namespace MIPStar.Connes.PinBalance

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open PinScore
open PinSide

variable {l w : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : CoStrategy (Slot l w) (Slot l w) Bit Bit H)
variable [NeZero l] (s : Scheme l w) (e : Fin l → Fin w)
variable (left : Fin l → Bool)

noncomputable def token (i : Fin l) :=
  if left i then S.alice (row i) 0 S.ψ else S.bob (row i) 0 S.ψ

noncomputable def prox (i : Fin l) (k : Pin w) :=
  ‖token S left i -
    S.alice (yes k) k.2 (S.bob (yes (s i).key) (s i).key.2 S.ψ)‖^2

theorem duality (i : Fin l) (t : Pin w) :
    4/5 * (‖token S left i -
      S.alice (yes (s i).key) (s i).key.2 (S.bob (yes t) t.2 S.ψ)‖^2 +
      prox S s left i t) +
      4 * mismatch (S.alice (yes (s i).key) (s i).key.2)
        (S.bob (yes (s i).key) (s i).key.2) S.ψ + 2 ≤ bill s e left S.corr (i,t) := by
  simp only [bill,chargeAt,prox,token]
  split
  next h =>
    rw [← swapCo_corr,item_eq]
    have k := dual
      (right_fx S (yes (s i).key) (s i).key.2) (right_fx S (yes t) t.2)
      (left_fx S (yes (s i).key) (s i).key.2) (left_fx S (yes t) t.2)
      (left_fx S (row i) 0) (S.comm _ _ _ _).symm (S.comm _ _ _ _).symm
      (S.comm _ _ _ _).symm (S.comm _ _ _ _).symm (S.comm _ _ _ _).symm
      (S.comm _ _ _ _).symm S.ψ
    rw [mismatch_swap,
      ← switch (S.comm (yes t) (yes (s i).key) t.2 (s i).key.2),
      ← switch (S.comm (yes (s i).key) (yes t) (s i).key.2 t.2),
      add_comm (‖_‖^2) (‖_‖^2)] at k
    exact k
  next =>
    rw [item_eq]
    exact dual (left_fx S _ _) (left_fx S _ _) (right_fx S _ _) (right_fx S _ _)
      (right_fx S _ _) (S.comm _ _ _ _) (S.comm _ _ _ _) (S.comm _ _ _ _)
      (S.comm _ _ _ _) (S.comm _ _ _ _) (S.comm _ _ _ _) _

end MIPStar.Connes.PinBalance
