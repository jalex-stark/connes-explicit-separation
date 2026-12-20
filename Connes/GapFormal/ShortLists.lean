import Connes.GapFormal.ListBound

/-! Dinur/paper/costpacked.tex sec:packed, 86-bit linear weights
and 21-bit prefix hashes. Repetitions in both indexed lists are allowed. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Lists
open Signal Wire Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- Number of storage cells in one cubic record (sec:packed). -/
abbrev cells := 1006273041740595200
/-- Index of a cell of the record (sec:packed). -/
abbrev Cell := Fin cells
/-- A cell together with one of the seven comparison rows (sec:packed). -/
abbrev Row := Cell × Fin 7
/-- Array of all seven field discrepancies per cell (sec:packed). -/
abbrev Rows (F : Type) := Row → F
/-- Nine-dimensional binary output space for the report hash (sec:packed). -/
abbrev Binary := Fin 9 → ZMod 2

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (q : Fintype.card F = 2^18)
include q

omit [Field F] [DecidableEq F] in
/-- Bound the cardinality of discrepancy arrays to justify the short list length (sec:packed). -/
lemma row_dimension : Fintype.card (Rows F) ≤ 2^(2^67) := by
  simp only [Rows,Row,Cell,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,q,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

/-- Choose the 86-bit list of field-linear discrepancy weights (sec:packed). -/
theorem weights : ∃ m : Weight → Rows F →ₗ[F] F,
    HS.Collision (Draw.uniform Weight) (fun i x => m i x) (2/262144) := by
  have h : Fintype.card Weight = 2*Fintype.card F*2^67 := by
    rw [q,Fintype.card_fin]
    decide
  obtain ⟨m,hm⟩ := short Weight F (Rows F) F (by decide) h (row_dimension F q)
  rw [q,show (↑(2^18:ℕ) : ℝ) = 262144 by norm_num] at hm
  exact ⟨m,hm⟩

set_option exponentiation.threshold 2048 in
omit [DecidableEq F] in
/-- Choose the 21-bit list of report hashes with nine-bit outputs (sec:packed). -/
theorem hashes [CharP F 2] : ∃ m : Index → Report F → Nine,
    HS.Collision (Draw.uniform Index) m W.collision := by
  letI := ZMod.algebra F 2
  have u : Fintype.card Binary = 512 := by
    simp only [Binary,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    decide
  have h : Fintype.card Index = 2*Fintype.card Binary*2^11 := by
    rw [u,Fintype.card_fin]
    decide
  have k : Fintype.card (Report F) ≤ 2^(2^11) := by
    simp only [Report,Fintype.card_fun,Fintype.card_fin,q,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  obtain ⟨m,hm⟩ := short Index (ZMod 2) (Report F) Binary (by decide) h k
  let e : Binary ≃ Nine := Fintype.equivOfCardEq (by rw [u,Fintype.card_fin])
  refine ⟨fun i x => e (m i x),?_⟩
  rw [u,show (2:ℝ)/↑(512:ℕ) = W.collision by norm_num [W.collision]] at hm
  exact rename hm e.injective

#print axioms row_dimension
#print axioms weights
#print axioms hashes
end MIPStar.GapFormal.ScalePrice.Lists
