import Connes.GapFormal.Frozen
import Connes.GapFormal.Density

/-! Dinur/paper/costrest.tex eq:inspect. Bound the payment for fixed
inspected pairs with all other slots drawn from the conditional skip law. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample Play
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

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
