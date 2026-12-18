module

public import Connes.Pack.Vectors

@[expose] public section
/-! On the signed state each packed event is supported on its reported
outcome for both trits. In particular every losing comparison annihilates
that event vector. -/
namespace MIPStar.Connes.Pack.Source

open Square Trit Finset
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {d w : ℕ} {s : Layout d w} {f : Fin w → View d}
  (L : Source s H)

theorem stays (i : Fin (d*2)) (a : J) :
    L.S.alice i a (L.S.alice i a L.S.ψ) = L.S.alice i a L.S.ψ := by
  calc
    _ = ∑ b, L.S.alice i a (L.S.alice i b L.S.ψ) := by
      symm
      apply sum_eq_single a
      · intro b _ h
        rw [L.mirror i b]
        exact L.zero _ _ _ h.symm
      · simp
    _ = _ := by rw [← map_sum,← _root_.sum_apply,L.S.alice_sum,
      one_apply_eq_self]

variable (g : paired s = true)
include g

theorem opposite (x : Fin d) (p q : K) (h : p ≠ q) :
    L.S.alice (pos x p) 2 L.S.ψ = L.S.ψ - L.S.alice (pos x q) 2 L.S.ψ := by
  apply eq_sub_of_add_eq
  rcases yes_no p with rfl|rfl <;> rcases yes_no q with rfl|rfl
  · contradiction
  · exact L.complement g x
  · rw [add_comm]; exact L.complement g x
  · contradiction

theorem support (x : Fin d) (p : K) (a : I) :
    piece L.S.alice x a (L.S.alice (pos x p) (fold p a) L.S.ψ) = L.vector x a := by
  by_cases h : split 0 a = p
  · subst p
    rw [fold,ite_eq_left rfl]
    exact L.stays _ _
  · rw [fold,ite_eq_right h,L.opposite g _ _ _ (Ne.symm h),map_sub,L.mirror _ 2]
    have e : slot (split 1 a) ≠ 2 := (show ∀ i, slot i ≠ 2 by decide) _
    have t := L.zero (pos x (split 0 a)) _ _ e
    unfold piece
    rw [t,sub_zero]
    rfl

theorem annihilate {r : Clip.Check (d*2) w} (m : r ∈ Clip.rules s)
    (a : I) (b : K) (e : r.accept (fold (branch r.x) a) b = false) :
    L.S.bob r.y b (L.vector (place r.x) a) = 0 := by
  have h := L.support g (place r.x) (branch r.x) a
  rw [pos_place] at h
  rw [← h,piece,← apply_comm (L.S.comm _ _ _ _),← apply_comm (L.S.comm _ _ _ _),
    L.ok r m _ _ e,map_zero]

theorem reject (x : Fin d) (y : Fin w) (a : I) (b : K)
    (e : (sheet s).test x y a b = false) : L.S.bob y b (L.vector x a) = 0 := by
  obtain ⟨r,m,rfl,rfl,k⟩ := Rule.some_failure _ _ (pairs s) e
  obtain ⟨q,t,rfl⟩ := List.mem_map.mp m
  exact L.annihilate g t _ _ k

include L in
theorem small_perfect [NeZero d] : (rect s).coValue = 1 := by
  apply (sheet s).perfect L.small (positive _ g)
  intro x y _ a b e
  change (⟪L.S.ψ,join L.S.alice x a (L.S.bob y b L.S.ψ)⟫_ℂ).re = 0
  have h : Commute (join L.S.alice x a) (L.S.bob y b) :=
    join_comm (fun i k => L.S.comm i y k b) x a
  rw [apply_comm h.eq,L.left_vec g,L.reject g x y a b e,inner_zero_right,Complex.zero_re]

#print axioms small_perfect

end
end MIPStar.Connes.Pack.Source
