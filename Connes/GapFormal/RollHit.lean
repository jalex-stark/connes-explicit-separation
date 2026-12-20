import Connes.GapFormal.RollTwo

/-! costtranscript.tex. Sum over decoder labels after resolving each polynomial hash. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))

open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
namespace Rules
variable (s : Rules F G) (j : Step) (z : Wide.V F) (k : Report F)
  (D : Projectors (Chain F) κ) (C : Projectors (Report F) ι)
  (K : Projectors G ι) (Y : Matrix κ ι ℂ)
local notation "D₃" => (HS.coarse D (triple j))
local notation "C₃" => (HS.coarse C (supply s.alphabet (z j) k))
local notation "D₂" => (HS.coarse D (fun a => Prod.fst (triple j a)))
local notation "C₂" => (HS.coarse C (readPair s.alphabet (z j)))

omit [DecidableEq κ]
/-- Resolve the sequential edge cost into grouped blocks for each label (sec:sums). -/
lemma hits_eq :
    s.hits j z k C K Y =
    ∑ g, grouped (supply s.alphabet (z j) k) (fun a => s.edge g j z a.1)
      (fun i => Y*C.E i*K.E g) := by
  simpa only [one_mul] using seq_coarse C K Y (supply s.alphabet (z j) k)
    (fun g a => s.edge g j z a.1) (fun _ => 1)

/-- Resolve both incoming charges into their appropriate block groups (sec:sums). -/
lemma asks_eq :
    s.asks j z k C K Y =
    ∑ g, (s.rate g j*grouped (supply s.alphabet (z j) k) (fun a => s.ask g j z a.1)
      (fun i => Y*C.E i*K.E g) +
      chi*grouped (readPair s.alphabet (z j)) (s.ask g j z) (fun i => Y*C.E i*K.E g)) := by
  rw [asks,seq_coarse C K Y (supply s.alphabet (z j) k)
    (fun g a => s.ask g j z a.1) (fun g => s.rate g j),
    seq_coarse C K Y _ (fun g => s.ask g j z) (fun _ => chi),sum_add_distrib]

/-- Bound expected correcting edges by the two charges under fresh sampling (sec:sums). -/
theorem hit (q : Fintype.card F = 2^18) :
    (Par).E (fun t => (Keys).E fun k =>
      s.hits j (Function.update z j t) k C K Y) ≤
    (Par).E (fun t => (Keys).E fun k =>
      s.asks j (Function.update z j t) k C K Y) := by
  simp only [hits_eq,asks_eq,Function.update_self,Draw.sum]
  exact sum_le_sum fun g _ => s.secret g j z (fun i => Y*C.E i*K.E g) q

#print axioms hit
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
