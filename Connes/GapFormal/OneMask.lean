import Connes.GapFormal.LinearMatching
import Connes.GapFormal.ActiveTilt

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

section
variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (S : Play n X Y A B ι κ)
  (k : X → Y → A → B → ℝ) (T : Finset (Fin n)) (b : Sample n X Y)
open scoped Classical

/-- Replace the pair at every tested coordinate, leaving all others fresh. -/
def fixAt (z : Sample n X Y) : Sample n X Y := fun i => if i ∈ T then b i else z i

omit [Fintype X] [Fintype Y] in
/-- An update at an uninspected coordinate commutes with fixing the inspected substring. -/
lemma fix_update {i : Fin n} (hi : i ∉ T) (z : Sample n X Y) (x : X) (y : Y) :
    fixAt T b (Function.update z i (x,y)) = Function.update (fixAt T b z) i (x,y) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [fixAt,hi]
  · simp [fixAt,e]

/-- Conditional payment after a successful inspection of T. -/
def scoreAt (i : Fin n) (z : Sample n X Y) :=
  ∑ u, ∑ v, if AllAt (copies n G) T z u v then
    k (z i).1 (z i).2 (u i) (v i) *
      S.corr (fun j => (z j).1) (fun j => (z j).2) u v else 0

/-- Total payment on all positions other than the inspected ones. -/
def score (z : Sample n X Y) := ∑ i ∈ Tᶜ, scoreAt G S k T i z

variable {K : Type} [Fintype K] [DecidableEq K]
  (s : (Fin n → A) → K) (r : (Fin n → B) → K)

/-- Identification of the entropy mass. -/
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

/-- Regroup matching labels to recover the fresh payment with the inspected substring fixed. -/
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

end

/-! Bound the payment for fixed
inspected pairs with all other slots drawn from the conditional skip law. -/
variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] [Nonempty Y] {G H : Game X Y A B}
  (S : Play n X Y A B ι κ) {k : X → Y → A → B → ℝ} {t p : ℝ}

/-- No positivity of the survival at the fixed mask is required. The game H governs the free
questions. The comparison on frozen positions is G's (eq:inspect). -/
theorem UnitCost.mask (h : UnitCost H k t) (ht : H.total ≠ 0)
    (hc : Comparison G) (hn : 0 ≤ t) (hp : 0 < p)
    (T : Finset (Fin n)) (b : Sample n X Y) :
    expect (copies n H) (fun z => score G S k T (fixAt T b z)) ≤
      t * budget p (expect (copies n H) (fun z => given G S T (fixAt T b z))) := by
  classical
  obtain ⟨C,_,s,r,hs⟩ := hc
  let l := Tᶜ.toList
  have hi (i) (h : i ∈ l) : i ∉ T := by simpa [l] using h
  have hψ : BridgeJoin.sq S.ψ = 1 := by rw [BridgeJoin.sq,S.norm_ψ,Complex.one_re]
  let L := fun z => alice S (fixAt T b z)
  let R := fun z => bob S (fixAt T b z)
  have hL (i) (h : i ∈ l) : LeftAt i L := by
    intro z x y y'
    simp only [L,fix_update _ _ (hi i h),alice_at S i (fixAt T b z) x y y']
  have hR (i) (h : i ∈ l) : RightAt i R := by
    intro z x x' y
    simp only [R,fix_update _ _ (hi i h),bob_at S i (fixAt T b z) x x' y]
  let α := tag T (fun _ => s) b
  let β := tag T (fun _ => r) b
  have he (z u v) : α u = β v ↔ AllAt (copies n G) T (fixAt T b z) u v := by
    refine (tag_match (copies n G) T (fun _ => s) (fun _ => r) (fun _ => hs) b u v).trans ?_
    unfold AllAt
    exact forall_congr' fun i => forall_congr' fun h => by rw [show fixAt T b z i = b i from
      if_pos h]
  have m := fixed_mass G S T b α β H he
  have d := h.matching ht hn S.ψ (coarse L (fun _ => α)) (coarse R (fun _ => β))
    hψ l (nodup_toList _) (part L (fun _ => α)) (part R (fun _ => β))
    (fun i e c z x y y' => by simp only [coarse,hL i e z x y y'])
    (fun i e c z x x' y => by simp only [coarse,hR i e z x x' y])
    (coarse_pos _ _) (coarse_pos _ _) (coarse_total _ _) (coarse_total _ _)
    (fun i e c j u z x y y' => by simp only [part,hL i e z x y y'])
    (fun i e c j v z x x' y => by simp only [part,hR i e z x x' y])
    (part_pos _ _) (part_pos _ _) (part_total _ _) (part_total _ _) hp m
  refine le_trans (le_of_eq ?_) d
  rw [show l.toFinset = Tᶜ by simp [l]]
  unfold score
  rw [expect_finite H Tᶜ (fun i z => scoreAt G S k T i (fixAt T b z))]
  exact sum_congr rfl fun i e => (fixed_payment G S k T b α β H he i (mem_compl.mp e)).symm

end MIPStar.GapFormal.ScalePrice
