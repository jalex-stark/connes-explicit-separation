import Connes.GapFormal.CorrectUpdate

/-! costdirections.tex. Minimize over finite feasible pairs in place of an infinite iteration. -/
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


variable (f : FunctionOn F)

/-- A stable pair of minimal error must have zero error (sec:directions). -/
theorem minimum [CharP F 2] (q : Fintype.card F = 2^18) (h : (Par).E (err f) < 172/1000) :
    ∃ (g : FunctionOn F) (S : Finset F),
      4456 ≤ #S ∧ distance f g ≤ 1/2 ∧ error g S = 0 := by
  obtain ⟨K,g,S,z⟩ := Stable.start q h
  let U := univ.filter fun a : FunctionOn F × Finset F => Stable f K a.1 a.2
  have p : U.Nonempty := ⟨(g,S),mem_filter.mpr ⟨mem_univ _,z⟩⟩
  obtain ⟨⟨u,T⟩,i,j⟩ := exists_min_image U (fun a => error a.1 a.2) p
  have k : Stable f K u T := (mem_filter.mp i).2
  obtain ⟨v,R,w,t⟩ := Stable.update q k
  have y : error u T ≤ error v R := j (v,R) (mem_filter.mpr ⟨mem_univ _,w⟩)
  exact ⟨u,T,k.count,by linarith only [k.moved,error_nn u T],
    by linarith only [error_nn u T,y,t]⟩

/-- A nonnegative function of zero subset average vanishes on that subset (sec:directions). -/
lemma avg_zero {S : Finset A} (s : S.Nonempty) (v : A → ℝ) (h : ∀ i, 0 ≤ v i)
    (k : avg S v = 0) : ∀ i ∈ S, v i = 0 := by
  apply (sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp
  rw [← avg_sum s,k,mul_zero]

#print axioms minimum
#print axioms avg_zero
end MIPStar.GapFormal.ScalePrice.Correction
