import Connes.GapFormal.LinearMatching
import Connes.GapFormal.Outcomes

/-! Dinur/paper/costrest.tex eq:inspect. Freeze the inspected positions
before the mixed exposure. Arbitrary full-string measurements are still
allowed on either side, with the frozen questions substituted. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample Play
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (S : Play n X Y A B ι κ)
  (k : X → Y → A → B → ℝ) (T : Finset (Fin n)) (b : Sample n X Y)
open scoped Classical

/-- Replace the pair at every tested coordinate, leaving all others fresh (eq:inspect). -/
def fixAt (z : Sample n X Y) : Sample n X Y := fun i => if i ∈ T then b i else z i

omit [Fintype X] [Fintype Y] in
/-- An update at an uninspected coordinate commutes with fixing the inspected substring
(eq:inspect). -/
lemma fix_update {i : Fin n} (hi : i ∉ T) (z : Sample n X Y) (x : X) (y : Y) :
    fixAt T b (Function.update z i (x,y)) = Function.update (fixAt T b z) i (x,y) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [fixAt,hi]
  · simp [fixAt,e]

/-- Conditional payment after a successful inspection of T (eq:inspect). -/
def scoreAt (i : Fin n) (z : Sample n X Y) :=
  ∑ u, ∑ v, if AllAt (copies n G) T z u v then
    k (z i).1 (z i).2 (u i) (v i) *
      S.corr (fun j => (z j).1) (fun j => (z j).2) u v else 0

/-- Total payment on all positions other than the inspected ones (eq:inspect). -/
def score (z : Sample n X Y) := ∑ i ∈ Tᶜ, scoreAt G S k T i z

variable {K : Type} [Fintype K] [DecidableEq K]
  (s : (Fin n → A) → K) (r : (Fin n → B) → K)

/-- Identification of the entropy mass (eq:inspect). -/
lemma fixed_mass (H : Game X Y A B)
    (h : ∀ z u v, s u = r v ↔ AllAt (copies n G) T (fixAt T b z) u v) :
    (∑ c, joint (copies n H) S.ψ (coarse (fun z => alice S (fixAt T b z)) (fun _ => s) c)
      (coarse (fun z => bob S (fixAt T b z)) (fun _ => r) c)) =
    expect (copies n H) (fun z => given G S T (fixAt T b z)) := by
  let L := fun z => alice S (fixAt T b z)
  let R := fun z => bob S (fixAt T b z)
  unfold joint coarse
  rw [← expect_sum (copies n H) (fun z c => pair S.ψ
    (BridgeJoin.group (L z).E s c) (BridgeJoin.group (R z).E r c))]
  simp only [BridgeJoin.group_match,given,← h]
  rfl

/-- Regroup matching labels to recover the fresh payment with the inspected substring fixed
(eq:inspect). -/
lemma fixed_payment [DecidableEq A] [DecidableEq B] (H : Game X Y A B)
    (h : ∀ z u v, s u = r v ↔ AllAt (copies n G) T (fixAt T b z) u v) (i : Fin n) (hi : i ∉ T) :
    (∑ c, valueAt H k S.ψ i
      (part (fun z => alice S (fixAt T b z)) (fun _ => s) c i)
      (part (fun z => bob S (fixAt T b z)) (fun _ => r) c i)) =
    expect (copies n H) (fun z => scoreAt G S k T i (fixAt T b z)) := by
  simp only [valueAt_eq,Independent.expect]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold part
  rw [regroup S.ψ _ _ _ _ (fun u : Fin n → A => u i) (fun v : Fin n → B => v i)]
  have e : fixAt T b z i = z i := if_neg hi
  simp only [← h,scoreAt,e]
  rfl

end MIPStar.GapFormal.ScalePrice
