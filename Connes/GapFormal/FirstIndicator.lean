import Connes.GapFormal.FirstQuartic

/-! costfirst.tex. Indicators for field letters given by seven bits. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)


/-- Linear selector for one binary value (sec:intermediate). -/
def gate (b : Bit) (x : F) := if b = 0 then 1+x else x

omit [Fintype F] in
/-- The selector tests equality on binary inputs (sec:intermediate). -/
lemma gate_exact (a b : Bit) : gate a (↑₂ b) = if a = b then 1 else 0 := by
  rcases binary a with h|h <;> rcases binary b with k|k <;> simp [gate,h,k,cancel]

/-- Multiply the selectors to recognize a bit pattern (sec:intermediate). -/
def pattern {n : ℕ} (a : Fin n → Bit) (x : Fin n → F) :=
  ∏ j : Fin n, gate (a j) (x j)

omit [Fintype F] in
/-- The product selects exactly the specified pattern (sec:intermediate). -/
lemma pattern_exact {n : ℕ} (a b : Fin n → Bit) :
    pattern a (fun i => ↑₂ (b i)) = if a = b then 1 else 0 := by
  simp only [pattern,gate_exact]
  split
  next h => subst a; simp
  next h =>
    obtain ⟨i,k⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg k)

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
/-- Bound the pattern degree by the sum over bit positions (sec:intermediate). -/
lemma pattern_degree {n d : ℕ} (a : Fin n → Bit) (x : F → Fin n → F)
    (h : ∀ j, Degree d (fun t => x t j)) :
    Degree (n*d) (fun t => pattern a (x t)) := by
  rw [show n*d = Fintype.card (Fin n)*d by rw [Fintype.card_fin]]
  refine prod_all (fun i t => gate (a i) (x t i)) fun i => ?_
  by_cases k : a i = 0
  · simp only [gate,if_pos k]; exact (Degree.const d 1).add (h i)
  simp only [gate,if_neg k]
  exact h i

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))

/-- Polynomial indicator of one of the 128 question letters (sec:intermediate). -/
def flags (a : Addr F) (z : Wide.V F) (u : Fin 128) :=
  pattern (Hash.rename.symm u) (pointBit r e a z)

/-- The indicator selects the true address letter on the grid (sec:intermediate). -/
lemma flags_exact (q : Fintype.card F = 2^18) (a : Addr F) (x : Cells) (u : Fin 128) :
    flags r e a (grid r x) u = if u = letter e a (position e x) then 1 else 0 := by
  have k := funext (bit_exact r e q a x)
  rw [flags,k,pattern_exact]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- The seven-bit question indicators have degree at most 28 (sec:intermediate). -/
lemma flags_degree (z : F → Wide.V F) (h : ∀ i, Degree 1 (fun t => z t i))
    (a : Addr F) (u : Fin 128) : Degree 28 (fun t => flags r e a (z t) u) :=
  pattern_degree _ (fun t => pointBit r e a (z t)) (bit_degree r e z h a)

#print axioms flags_exact
#print axioms flags_degree
end MIPStar.GapFormal.ScalePrice.First
