import Connes.GapFormal.QuadQuadratic
import Connes.GapFormal.QuadTicket

/-! costfirst.tex sec:intermediate. Explicit gap margin with the true seven-bit Ticket input. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096
namespace Seed

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (d : Projection F F (Fin 128))

/-- Evaluation sites of the first quadratic step (sec:intermediate). -/
abbrev Domain (F : Type) := Site (Fin 16) F
/-- Full quadratic address alphabet of the first step (sec:intermediate). -/
abbrev Addr (F : Type) := Address (Fin 16) F F

omit [Field F] [DecidableEq F] in
/-- The first power has 171 field symbols per question (sec:intermediate). -/
theorem size : Fintype.card (Addr F) = Fintype.card F ^ 171 := by
  rw [address_card,Fintype.card_fin]
  rw [show Nat.choose (16+2) 2 = 153 by decide,← pow_add,← pow_succ']

omit [DecidableEq F] in
/-- Uniform independent addresses have a perfect commuting strategy with all mirrors
(sec:intermediate). -/
theorem mirrors : Mirrors (powered d d (Fin 16) G).V :=
  mirrored G perfect (word (M:=Fin 16) d) (word (M:=Fin 16) d)

/-- The first quadratic power needs only the .999 rejection margin used
in the recovery argument (sec:intermediate). -/
theorem margin (q : Fintype.card F = 2^18) :
    (powered d d (Fin 16) G).qValue ≤ 1-999/1000 := by
  have ht : G.total ≠ 0 := by rw [total]; norm_num
  obtain ⟨f,g,e⟩ := summary
  have cmp : Comparison G := ⟨Label,inferInstance,f,g,e⟩
  refine quadratic (M:=Fin 16) d d free cmp ht gap (by positivity)
    (r:=99/100) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [q,Fintype.card_fin]
  norm_num

end Seed
end MIPStar.GapFormal.Power
