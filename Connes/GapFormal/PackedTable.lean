import Connes.GapFormal.Likelihood
import Connes.GapFormal.Capped

/-! Dinur/paper/costterminal.tex. Specify the final verifier by an actual
finite description, using one common scaling of the integer weights.
Every conclusion refers to this particular table. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur Connes.Dinur.Transfer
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

variable {t : Tariff}

/-- Structural properties of a terminal slot, separate from the operator bound (sec:terminal). -/
structure Rules (t : Tariff) (G : Game X Y A B)
    (c : Codec t.widths X A) (e : Codec t.widths Y B) : Prop where
  nz : G.total ≠ 0
  discrete : Discrete G
  comparison : Comparison G
  mirrors : Mirrors G.V
  visible : Visible G c e
  left : t.HasLaw G (fun z => c.kind z.1)
  right : t.HasLaw G (fun z => e.kind z.2)

namespace Rules
variable {G : Game X Y A B} {c : Codec t.widths X A} {e : Codec t.widths Y B}

/-- The table is an encoding of exactly the specified product, cap and test (sec:terminal). -/
def game (h : Rules t G c e) (n q a : ℕ) : CGame :=
  encodeGame (capped G c e n q a)
    (Discrete.mapped_game _ _ _ _ (Discrete.power G h.discrete n))

variable [Nonempty X] [Nonempty Y]

/-- A uniform strict cutoff on the actual CGame, including the flag (sec:terminal). -/
theorem finish {n q a : ℕ} {v s b : ℝ} (h : Rules t G c e)
    (tails : t.widths.Tail n q a b) (bound : (G.pow n).qValue ≤ s)
    (price : s + 4*Real.exp (-b) < v) :
    let C := h.game n q a
    C.coValue = 1 ∧ C.qValue < v ∧ C.nX ≤ 2^(q+1) ∧ C.nY ≤ 2^(q+1) ∧
      C.nA ≤ 2^a ∧ C.nB ≤ 2^a := by
  have hd : Discrete (capped G c e n q a) :=
    Discrete.mapped_game _ _ _ _ (Discrete.power G h.discrete n)
  have ht : (capped G c e n q a).total ≠ 0 := by
    rw [capped,mapped_total,Game.total_pow]
    exact pow_ne_zero _ h.nz
  obtain ⟨u,w⟩ := encode_values _ hd
  have hco := Mirrors.co_one _ (capped_mirrors G c e h.mirrors h.visible n q a) ht
  have hq := capped_bound G c e h.left h.right tails bound
  exact ⟨u.trans hco,w.trans_lt (hq.trans_lt price),c.question_card n q,e.question_card n q,
    (Fintype.card_fin _).le,(Fintype.card_fin _).le⟩

variable {I : Type} {p : I → Price} {k : I → CountLaw.Cut} {r : Rates}

/-- Realize every TrialCost.Trial at the advertised cuts (sec:terminal). -/
theorem estimates {n : ℕ} {g : ℝ} (h : Rules t G c e)
    (pr : t.Prices r g) (ok : ∀ i, Admissible n r (p i) (k i))
    (localBounds : ∀ i, LocalCost G r (p i) (t.tilt c.kind e.kind)) :
    Estimates G n r p k :=
  all_estimates h.nz h.comparison (t.tilt_mean G pr _ _ h.left h.right)
    (t.tilt_var G pr _ _ h.left h.right) (fun i => (ok i).index) localBounds

end Rules
#print axioms encode_values
#print axioms Rules.finish
#print axioms Rules.estimates
end MIPStar.GapFormal.Signal
