import Connes.GapFormal.Capped

/-! Dinur/paper/costterminal.tex. Specify the final verifier by an actual
finite description, using one common scaling of the integer weights.
Every conclusion refers to this particular table. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {X Y A B : Type}

/-- Choice of an exact integer realization before any relabelling (sec:terminal). -/
structure IntegerWeights (G : Game X Y A B) where
  c : ℝ
  w : X → Y → ℕ
  hn : c ≠ 0
  eq : ∀ x y, G.w x y = c * w x y

/-- Choose a common integer realization of the discrete weights (sec:terminal). -/
def weights (G : Game X Y A B) (h : Discrete G) : IntegerWeights G :=
  Classical.choice <| by
    obtain ⟨c,w,hn,he⟩ := h
    exact ⟨⟨c,w,hn,he⟩⟩

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The integer table built from a weighted finite verifier (sec:terminal). -/
def encodeGame (G : Game X Y A B) (h : Discrete G) :=
  describe G (weights G h).w (Fintype.equivFin X) (Fintype.equivFin Y)
    (Fintype.equivFin A) (Fintype.equivFin B)

/-- Passing to the integer table preserves both suprema (sec:terminal). -/
theorem encode_values (G : Game X Y A B) (h : Discrete G) :
    (encodeGame G h).coValue = G.coValue ∧ (encodeGame G h).qValue = G.qValue := by
  let e := describe_labels G (weights G h).w (Fintype.equivFin X) (Fintype.equivFin Y)
    (Fintype.equivFin A) (Fintype.equivFin B) (weights G h).hn (weights G h).eq
  exact ⟨e.co_eq.symm,e.q_eq.symm⟩
end MIPStar.GapFormal.Signal
