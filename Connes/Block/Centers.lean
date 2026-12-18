module

public import Connes.Block.Pinch

@[expose] public section
/-! Center approximation and clipped means in NORMALIZATION.md §6.2. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound ConnesDrift Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d} (Q : Resolution B)

theorem pyth_mem (B : Alg d) {b : M d} (hb : b ∈ B) (x : M d) :
    q (x-b) = q (x-E B x) + q (E B x-b) := by
  have h := E_pyth B (x-b)
  rw [map_sub,E_fix B hb,sub_sub_sub_cancel_right] at h
  linarith

theorem E_bracket (B : Alg d) {v : M d} (hv : v ∈ B) (x : M d) :
    E B (bracket v x) = bracket v (E B x) := by
  rw [bracket,bracket,map_sub,E_left B hv,E_right B _ hv]

/-- The same family of unitary tests controls both the discarded corners and
the distance of the compressed statistic to the center. -/
theorem second_moment (hq : ∀ z ∈ Z B, IsSelfAdjoint z → Q.scalar z)
    (x : Q.I → M d) (hn : ∀ k, ‖x k‖ ≤ 1) (ha : ∀ k, (x k)ᴴ = x k)
    (hx : ∀ k, ip (Q.p k) (x k) = 0) {r g : ℝ}
    (h : ∀ v ∈ unitsOf B, ∑ k, q (bracket (v * Q.p k) (x k)) ≤ r)
    (hy : ∃ b ∈ B, q (pinch Q x - b) ≤ g) :
    ∑ k, q (x k * Q.p k) ≤ r + g := by
  let y := pinch Q x
  let m := ∑ k, q (x k * Q.p k)
  have hc : IsSelfAdjoint (E (Z B) y) := by
    change (E (Z B) y)ᴴ = E (Z B) y
    rw [← E_adj, pinch_adj Q x ha]
  have hz0 : E (Z B) y = 0 := by
    apply (q_eq_zero _).mp
    rw [← ip_self, E_pair (Z B) (E_mem (Z B) y)]
    exact pinch_pair Q x hx (hq _ (E_mem (Z B) _) hc)
  have hu (v : M d) (hv : v ∈ unitsOf B) :
      q (bracket (E B y) v) ≤ r + q y - m := by
    rw [bracket_flip,← E_bracket B hv.1]
    refine (E_q B (bracket v y)).trans ?_
    have ht : q (bracket v y) + m ≤ (∑ k, q (bracket (v*Q.p k) (x k))) + q y :=
      pinch_energy Q (preserves_unit Q hv) x
    linarith only [ht,h v hv]
  obtain ⟨z,hz,hcomm,hzq⟩ := average B B le_rfl (E_mem B y)
    (E_contract B (pinch_norm Q x hn)) hu
  have hz' : z ∈ Z B := memZ.mpr ⟨hz,hcomm⟩
  have hle := E_best (Z B) hz' y
  rw [hz0, sub_zero, pyth_mem B hz] at hle
  obtain ⟨b,hb,hbq⟩ := hy
  have he : q (y - E B y) ≤ g := (E_best B hb y).trans hbq
  change m ≤ r + g
  linarith only [hle,he,hzq]

variable {F : Frame A} (W : Weights F)

/-- Choose all the clipping thresholds for zero conditional mean. -/
theorem centered : ∃ c : Q.I → ℝ, ∀ k, ip (Q.p k) (H W (c k)) = 0 := by
  have h (k : Q.I) : ∃ t : ℝ, ip (Q.p k) (H W t) = 0 := by
    obtain ⟨t,ht⟩ := centre (m Q W k) W.height (fun i => q_pos _)
    refine ⟨t,?_⟩
    rw [H,W.res.diag_ip]
    simp only [← W.res.overlap_ip Q]
    exact ht
  choose c hc using h
  exact ⟨c,hc⟩

#print axioms second_moment
#print axioms centered

end
end MIPStar.Connes.Block
