import Connes.GapFormal.MessageBits

/-! Dinur/paper/costscaleprice.tex, sec:scaleprice. Minimal fixed-length codes for the
four physical alphabets. Injectivity is required on each entire alphabet. -/
namespace MIPStar.GapFormal

/-- A fixed length binary index as in sec:scaleprice exists exactly up to the cardinality
of the bit strings of that length, including the case of zero bits. -/
theorem binary_index_iff (n w : ℕ) :
    Nonempty (Fin n ↪ (Fin w → Bool)) ↔ Nat.clog 2 n ≤ w := by
  rw [Function.Embedding.nonempty_iff_card_le,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_fin,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

/-- In sec:scaleprice the four messages are encoded separately. This characterizes
`messageBits` as the least total length for injective fixed-length binary codes. -/
theorem messageBits_le_iff (C : CGame) (budget : ℕ) :
    messageBits C ≤ budget ↔
      ∃ x y a b : ℕ, x+y+a+b ≤ budget ∧
        Nonempty (Fin C.nX ↪ (Fin x → Bool)) ∧ Nonempty (Fin C.nY ↪ (Fin y → Bool)) ∧
        Nonempty (Fin C.nA ↪ (Fin a → Bool)) ∧ Nonempty (Fin C.nB ↪ (Fin b → Bool)) := by
  simp only [binary_index_iff,messageBits]
  constructor
  · intro h
    exact ⟨_,_,_,_,h,le_rfl,le_rfl,le_rfl,le_rfl⟩
  · rintro ⟨x,y,a,b,h,hx,hy,ha,hb⟩
    omega

/-- The separate byte ceilings of sec:scaleprice minimize the total number of bytes
when each fixed-length message occupies a whole number of bytes. -/
theorem messageBytes_le_iff (C : CGame) (budget : ℕ) :
    messageBytes C ≤ budget ↔
      ∃ x y a b : ℕ, x+y+a+b ≤ budget ∧
        Nonempty (Fin C.nX ↪ (Fin (8*x) → Bool)) ∧ Nonempty (Fin C.nY ↪ (Fin (8*y) → Bool)) ∧
        Nonempty (Fin C.nA ↪ (Fin (8*a) → Bool)) ∧ Nonempty (Fin C.nB ↪ (Fin (8*b) → Bool)) := by
  simp only [binary_index_iff,messageBytes]
  constructor
  · intro h
    refine ⟨_,_,_,_,h,?_,?_,?_,?_⟩ <;> omega
  · rintro ⟨x,y,a,b,h,hx,hy,ha,hb⟩
    omega

#print axioms binary_index_iff
#print axioms messageBits_le_iff
#print axioms messageBytes_le_iff
end MIPStar.GapFormal
