import Connes.GapFormal.CorrectSort

/-! costdirections.tex. The starting set from the finite tail estimate. -/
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


variable [Fintype A] [Nonempty A] (e : A → ℝ)

/-- Choose at least 13108 directions with a uniform margin and controlled mean error
(sec:directions). -/
theorem select (q : Fintype.card A = 2^18) (p : ∀ i, 0 ≤ e i)
    (h : (Draw.uniform A).E e < 172/1000) :
    ∃ (S : Finset A) (t : ℝ), 13108 ≤ #S ∧ 0 < t ∧
      (∀ i ∈ S, e i ≤ Plane.cutoff-t) ∧ avg S e ≤ 172/1000 ∧
      unit^2 ≤ (#S:ℝ)*t^2 := by
  have q' : Fintype.card A = 262144 := q
  have k : (∑ i ∈ range 262144, stat e i) < 262144*(172/1000) := by
    rw [← q',sum_stat]
    rw [← avg_univ,avg,card_univ,div_lt_iff₀ (by positivity),q'] at h
    rw [mul_comm (262144:ℝ)]
    exact_mod_cast h
  obtain ⟨i,l,w,t⟩ := exists_stat (stat e) (stat_nn e p) k
  have z := large_trim e i (q'.symm ▸ w) t
  let S := trim univ e (Plane.cutoff-step i)
  have s : S.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) z)
  refine ⟨S,step i,?_,step_pos i,fun _ hi => trim_le hi,?_,?_⟩
  · exact le_trans (Nat.succ_le_succ l) z
  · exact (trim_mean s).trans ((avg_univ e).le.trans h.le)
  · rw [← step_square i]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast z) (sq_nonneg _)

#print axioms select
end MIPStar.GapFormal.ScalePrice.Correction
