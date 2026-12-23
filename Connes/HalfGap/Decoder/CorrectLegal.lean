import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.CorrectCondition
import Connes.HalfGap.Decoder.DecodeCoarse
import Connes.HalfGap.Decoder.DecodeModes
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HarmonicDrift
import Connes.HalfGap.Decoder.PaidDensity
import Connes.HalfGap.Decoder.PromptMove
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.ShiftTriangle
import Connes.HalfGap.Decoder.StackFactors
import Connes.HalfGap.Decoder.WordStep

/-! costdirections.tex and costrank.tex. Classical degree-fourteen decoder. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)

/-- A correction of zero cost leaves the point function unchanged (sec:directions). -/
lemma unchanged {f : FunctionOn F} {s : F} (h : err f s = 0) : f = improve f s := by
  have i := avg_zero univ_nonempty (lossAt f s) (fun x => miss_nn _ _)
    ((avg_univ _).trans h)
  funext x
  have j := i x (mem_univ _)
  by_contra e
  simp [lossAt,Grove.Decode.miss,e] at j

/-- Mean error below 0.172 gives a legal label at relative distance at most one half
(sec:directions). -/
theorem correct [CharP F 2] (q : Fintype.card F = 2^18) (f : FunctionOn F)
    (h : (Par).E (err f) < 172/1000) :
    ∃ g : Codes.Label F, distance f g.val ≤ 1/2 := by
  obtain ⟨g,S,k,t,p⟩ := minimum f q h
  have e := avg_zero (S:=S) (card_pos.mp (by omega)) (err g) (err_nn g) p
  refine ⟨⟨g,Codes.restore S (by omega) g ?_⟩,t⟩
  intro s hs x
  have z := improve_degree g x s
  rw [← unchanged (e s hs)] at z
  exact z

/-- Every law at the Scale Price threshold has a decoded legal label with the
exact univariate root and incidence errors of eq:momentgoal. -/
theorem collision [CharP F 2] (q : Fintype.card F = 2^18) : Grove.Decode.Collision F := by
  intro ρ h
  have k := modes ρ q h
  rw [← err_avg] at k
  obtain ⟨g,i⟩ := correct q (mode ρ) k
  exact recover_near ρ g q h i

end MIPStar.GapFormal.Dim17.Correction
end

/-! The complete decoder price in dimension 17 and degree 13. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Codes
open Signal

/-- Every compatible batch has the proved price, for lines with directional degree 13. -/
theorem priced {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (q : Fintype.card F = 2^18) (s : Fin 17 ↪ F) (b : Bundle F) (k : Hash.Masks F)
    (hk : k.Fits b) : Grove.Priced s b :=
  trace_price s q (static_trace s q (score_static s q
    (collision_score s (Correction.collision q)))) b k hk

end MIPStar.GapFormal.Dim17.Codes
end
