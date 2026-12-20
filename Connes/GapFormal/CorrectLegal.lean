import Connes.GapFormal.CorrectMinimum

/-! costdirections.tex and costrank.tex. Classical degree-fourteen decoder. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Correction
open Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss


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

#print axioms correct
#print axioms collision
end MIPStar.GapFormal.ScalePrice.Correction
