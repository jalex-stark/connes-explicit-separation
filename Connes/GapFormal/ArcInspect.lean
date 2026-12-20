import Connes.GapFormal.ArcMean

/-! costfirst.tex. Translate the rectangular transcript proof to bipartite events. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open Stage
variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)
variable [Fintype G] (u : ι × κ → ℂ)
  (P : Projectors G ι) (C : Prefix F ι) (D : Full F κ) (s : Rules F G)

/-- Disagreement of the opened transcript triple with the prefix report (sec:intermediate). -/
def opened (E : Fin 4 ↪ F) :=
  (Steps).E fun j => (Pk).E fun p =>
    err u (C j (past j p.1)) (D p) ok ok (supply E (p.1 j) p.2) (triple j)

/-- Disagreement of a decoded node value with the reported claim (sec:intermediate). -/
def claim (i : Node) := (Pk).E fun p =>
  err u P (D p) s.ok ok (s.y p.1 i) (fun a => a.1 i)

/-- The opening error is nonnegative (sec:intermediate). -/
lemma opened_nn (E : Fin 4 ↪ F) : 0 ≤ opened u C D E :=
  Draw.nn _ fun _ => Draw.nn _ fun _ => err_nn ..

/-- Every node comparison error is nonnegative (sec:intermediate). -/
lemma claim_nn (i) : 0 ≤ claim u P D s i := Draw.nn _ fun _ => err_nn ..

/-- Identify the transcript matrix cost with the node comparison event (sec:intermediate). -/
lemma claim_eq (i) :
    mean D (flipped P) (rect u)ᵀ (s.broken i) = claim u P D s i := by
  apply Draw.cong
  intro p
  unfold Rules.broken
  rw [bill_mass,HS.mass_right]
  unfold err
  congr 1
  funext g a
  simp [Rules.bad,Stack.disagree]

omit [Fintype G] in
/-- Identify average stage cost with the physical opening error (sec:intermediate). -/
lemma opened_eq :
    s.openError D (fun j x => flipped (C j x)) (rect u)ᵀ = opened u C D s.alphabet := by
  apply Draw.cong
  intro j
  apply Draw.cong
  intro p
  rw [Rules.price,wrong_bill,bill_mass,HS.mass_right]
  unfold err
  congr 1
  funext i a
  simp only [Stack.disagree,Bool.true_and]
  exact decide_eq_decide.mpr ne_comm

/-- Bound initial claim error by the terminal and opening comparisons (sec:intermediate). -/
theorem inspect (q : Fintype.card F = 2^18) :
    claim u P D s 0 ≤ 5/3*(claim u P D s (Fin.last 153)+192*opened u C D s.alphabet) := by
  have h := s.correction D (fun j x => flipped (C j x)) (flipped P) (rect u)ᵀ q
  rwa [Rules.firstError,Rules.finalError,claim_eq,claim_eq,opened_eq] at h

#print axioms inspect
end MIPStar.GapFormal.ScalePrice.First.Arc
