import Connes.GapFormal.Inspection
import Connes.GapFormal.QuadScreen
import Connes.Dinur.SignalTicket

/-! costpower.tex sec:qpower. Reuse the verified seven-bit recoding of Ticket. -/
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
/-- Four comparison labels of the verified seven-bit input game (sec:qpower). -/
abbrev Label := Fin 2 × Bool


/-- Input game at the exact alphabet sizes used in the circuit (sec:qpower). -/
def G : Game (Fin 128) (Fin 128) (Fin 4) (Fin 4) := Seven.board.played

/-- Recover the commuting witness data for the recoded input (sec:qpower). -/
theorem perfect : Mirrors G.V := by
  obtain ⟨H,_,_,_,T,proj,h⟩ := Seven.mirrored
  let S : Synchronous Seven.Tag (Fin 4) := ⟨T.corr,⟨H,_,_,_,T,rfl⟩,
    agree_of_projective T (fun z a => (proj z a).1) (fun z a => (proj z a).2.2)⟩
  refine ⟨_,_,_,S,Sum.inl,Sum.inr,fun _ => id,fun _ => id,?_⟩
  intro x y a b hn
  exact Bool.eq_true_of_not_eq_false fun hf => hn (h x y a b hf)

/-- Write the recoded verifier as equality of two comparison summaries (sec:qpower). -/
theorem summary :
    ∃ f g : Fin 128 → Fin 128 → Fin 4 → Label,
      ∀ x y a b, G.V x y a b = true ↔ f x y a = g x y b := by
  choose f g e using Seven.summary.2.2
  exact ⟨f,g,e⟩

/-- The seven-bit input is a comparison game (sec:qpower). -/
theorem cmp : Comparison G := by
  obtain ⟨f,g,e⟩ := summary
  exact ⟨Label,inferInstance,f,g,e⟩

/-- Use the verified finite-dimensional gap for the recoded input (sec:qpower). -/
theorem gap : G.qValue ≤ 1 - (1/2:ℝ)^270 := Seven.q_bound

/-- Evaluate the total weight of its question pairs (sec:qpower). -/
theorem total : G.total = 16384 := by
  have e : ∀ x y, G.w x y = 1 := Seven.weight
  norm_num [Game.total,e]

/-- Its two questions are independent and uniform (sec:qpower). -/
theorem free : Free G := by
  intro x y
  have w : G.w x y = 1 := Seven.weight x y
  rw [Game.μ,w,total]
  norm_num [Draw.uniform]

#print axioms perfect
#print axioms summary
#print axioms gap
#print axioms free
end Seed
end MIPStar.GapFormal.Power
