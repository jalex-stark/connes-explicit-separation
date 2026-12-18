module

public import Connes.Weighted.Phase

@[expose] public section
/-! Four successive gains from middle coarea. All bounds are finally
renormalized by the norm of the last nonzero projection. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n : ℕ} {B : Base d} {P Q : CMatrix d}

/-- The estimates on the corner before polar completion. -/
structure Corner (B : Base d) (Q : CMatrix d) : Prop where
  proj : IsStarProjection Q
  pos : 0 < hsNorm Q
  moves : ∀ i, disp (B.G i) Q ≤ budget 5050 (hsNorm Q)
  aux : disp B.z Q ≤ budget 200 (hsNorm Q)
  tests : Passed Q (budget 5050 (hsNorm Q)) (targetTest B)

theorem Start.four [NeZero d] (h : Start B P) :
    ∃ Q, Stage B (2^26) P Q 0 5070 5476 2727 := by
  have h0 : Stage B (2^26) P P (4096+12288) 2760 5480 2731 :=
    ⟨h.proj,h.energy,h.paid,by rw [sub_self,hsNorm_zero]; exact budget_nonneg _ h.pos.le⟩
  obtain ⟨_,h1⟩ := h0.next (j:=4000) (m:=5479) (l:=2730) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,h2⟩ := h1.next (k:=8192) (j:=4610) (m:=5478) (l:=2729) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_,h3⟩ := h2.next (k:=4096) (j:=4920) (m:=5477) (l:=2728) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h3.next (k:=0) rfl (by decide) (by decide) (by decide) (by decide) (by decide)

theorem change_scale {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ 2*y) {i j : ℕ} (hij : i < j) :
    budget j x ≤ budget i y := by
  apply (budget_mono j h).trans
  rw [show budget j (2*y) = 2*budget j y by rw [budget,budget]; ring]
  exact budget_scale (m:=1) hy (by norm_num) (by omega)

-- As in CrownFinish, kept local to avoid depending on reconstruction.
private theorem move_change (x : UnitaryMatrix d) (X Y : CMatrix d) :
    disp x X ≤ disp x Y + 2*hsNorm (X-Y) := by
  unfold disp
  apply (triangle _ (act x Y) _).trans
  rw [← map_sub, act_norm, two_mul, ← add_assoc, add_comm (hsNorm (_ - Y))]
  have m := triangle (act x Y) Y X
  rw [hsNorm_sub_comm Y X] at m
  linarith only [m]

theorem Start.corner [NeZero d] (h : Start B P) : ∃ Q, Corner B Q := by
  obtain ⟨Q,q⟩ := h.four
  have ha := h.pos.le
  have hb := hsNorm_nonneg Q
  have hs : hsNorm P ≤ 2*hsNorm Q := by
    have ht := hs_triangle Q P
    rw [hsNorm_sub_comm Q P] at ht
    have he := q.near.trans (budget_le (n:=1) ha (by decide))
    have hu : budget 1 (hsNorm P) + budget 1 (hsNorm P) = hsNorm P :=
      (budget_double 0 _).trans (budget_zero _)
    linarith only [he,hu,ht]
  have hc {i j : ℕ} (hij : i < j) := change_scale hb hs hij
  refine ⟨Q,q.proj,by linarith only [h.pos,hs],?_,?_,?_⟩
  · intro i
    apply (disp_le_sqrt B.G Q i (k:=6) (by norm_num) (by norm_num)).trans
    apply (mul_le_mul_of_nonneg_left q.energy (by norm_num : (0:ℝ) ≤ 6)).trans
    exact (budget_scale (k:=5051) (m:=3) ha (by norm_num) (by decide)).trans (hc (by decide))
  · apply (move_change B.z Q P).trans
    rw [hsNorm_sub_comm Q P]
    have hd := q.near.trans (budget_le (n:=2727) ha le_rfl)
    have he := (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)).trans
      (budget_scale (k:=2726) (m:=1) ha (by norm_num) (by decide))
    exact ((add_le_add h.aux he).trans (budget_sum (k:=201) ha (by decide) (by decide))).trans
      (hc (by decide))
  · intro j
    have ht := q.paid.at_start (budget_nonneg _ ha) q.proj.nonneg
      (sub_nonneg.mp q.proj.one_sub_nonneg)
    exact WeightedNear.mono (ht.target j) (hc (by decide))

#print axioms Start.four
#print axioms Start.corner
end MIPStar.Connes.Weighted
