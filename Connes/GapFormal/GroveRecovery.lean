import Connes.GapFormal.GroveCutoff

/-! Dinur/paper/costscaleprice.tex. Isolate only the physical
failure price for the explicit optimal decoder, now that cutoff holds. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

open Codes
variable [Field F] [DecidableEq F] (s : Fin 18 ↪ F) (b : Bundle F)
local notation "E₀" => (b.geometry s)

/-- Physical failure cost for the optimizer with a half-score fallback (sec:scaleprice). -/
def Priced : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Instruments F ι) (N : Instruments F κ)
    (m : Player (scan (E₀) M) (report s)) (n : Player (scan (E₀) N) (report s))
    (v : ι × κ → ℂ),
    fail₂ v m n ≤ W.wp*(E₀).rawP M N v + W.wj*(E₀).rawJ M N v

omit [Fintype F] [DecidableEq F] in
/-- The decoder accepts exactly the outcomes carrying a label (sec:scaleprice). -/
lemma ok_eq : Codes.ok (F:=F) = Option.isSome := rfl

/-- Under the failure price bound the optimal measurements supply both recovery estimates
(sec:scaleprice). -/
theorem recovery [CharP F 2] (q : Fintype.card F = 2^18) (cost : Priced s b) :
    b.Recovers s := by
  intro ι κ _ _ _ _ M N
  obtain ⟨m⟩ := exists_player (scan (E₀) M) (report s)
  obtain ⟨n⟩ := exists_player (scan (E₀) N) (report s)
  refine ⟨m.measurement,n.measurement,fun v => ?_,fun v => ?_⟩
  · rw [ok_eq,actual_fail]
    exact cost ι κ M N m n v
  · rw [ok_eq,actual_fail,actual_loss v (E₀) M N (reading s) m n]
    exact cutoff v (design b s q) M N m n q

#print axioms recovery
end Grove
end MIPStar.GapFormal.ScalePrice
