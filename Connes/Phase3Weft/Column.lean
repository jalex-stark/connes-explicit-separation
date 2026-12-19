import Connes.Phase3Weft.Hinge

/-! At a fixed Bob answer, a rejected box fixes one Alice bit.
The second bit can be summed out exactly in the matching order.
Average the two orders before charging the commutator. -/
namespace MIPStar.Connes.Phase3Weft
open Square Matrix AltPort Finset Weft
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {P R : Obs d} {Q : Obs k} {ε : ℝ}
set_option maxHeartbeats 1300000

theorem part_energy (P : Obs d) (i : J) (p : Bool) (X : Rect d k) :
    size (part P i p*X)^2 = ∑ a, if sign a i = p then size (P.P a*X)^2 else 0 := by
  rw [Energy.rows P]
  apply sum_congr rfl
  intro a _
  rw [← Matrix.mul_assoc,part,Obs.pick,P.at_left,Matrix.smul_mul]
  by_cases h : sign a i = p <;> simp [h,bit,size]

theorem part_total (P : Obs d) (i : J) (X : Rect d k) :
    ∑ p, size (part P i p*X)^2 = size X^2 := by
  rw [Fintype.sum_bool,part_energy,part_energy,← sum_add_distrib,Energy.rows P X]
  apply sum_congr rfl
  intro a _
  cases sign a i <;> simp

theorem part_bound {i : J} {p : Bool} (V : M k)
    (h : ∀ a, sign a i = p → 32*size (P.P a*T*V) ≤ ε) :
    size (part P i p*T*V)^2 ≤ 2*(ε/32)^2 := by
  have card : (univ.filter (fun a => sign a i = p)).card = 2 :=
    (show ∀ i p, (univ.filter (fun a => sign a i = p)).card = 2 by decide) i p
  rw [Matrix.mul_assoc,part_energy,← sum_filter]
  refine le_trans (sum_le_sum (g:=fun _ => (ε/32)^2) ?_) ?_
  · intro a ha
    rw [← Matrix.mul_assoc]
    apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
    linarith only [h a (mem_filter.mp ha).2]
  · rw [sum_const,card,nsmul_eq_mul,Nat.cast_ofNat]

theorem basket {i j : J} (e : i ≠ j) (p : Bool) (f : Bool → ℝ) :
    ∑ a : I, (if sign a i = p then f (sign a j) else 0) = ∑ q, f q := by
  let F : Bool × Bool → ℝ := fun r => if r.1 = p then f r.2 else 0
  change ∑ a : I, F (twoBits e a) = _
  rw [(twoBits e).sum_comp F,Fintype.sum_prod_type]
  cases p <;> simp [F]

def blend (A B : M d) (T : Rect d k) (V : M k) :=
  (size (B*A*T*V)^2 + size (A*B*T*V)^2)/2

theorem blend_comm (A B : M d) (T : Rect d k) (V : M k) :
    blend A B T V = blend B A T V := by
  unfold blend
  rw [add_comm]

theorem blend_le (P R : Obs d) (i j : J) (p q : Bool) (T : Rect d k) (V : M k) :
    6 * blend (part P i p) (part R j q) T V ≤
      15*size (part R j q * (part P i p*T*V))^2 + 4*size (comm P R i j T * V)^2 := by
  have h := weighted (part P i p * part R j q * T * V) (part R j q * part P i p * T * V)
  rw [← size_neg (_-_),neg_sub,separate] at h
  unfold blend
  rw [Matrix.mul_assoc (part R j q) (part P i p) T,
      Matrix.mul_assoc (part R j q) (part P i p*T) V] at h ⊢
  linarith only [h]

theorem column {i j : J} (e : i ≠ j) (V : M k) (w : I → Bool)
    (same : ∀ a b, w a = false → w b = false → sign a i = sign b i)
    (h : ∀ a, w a = false → size (part P i (sign a i)*T*V)^2 ≤ 2*(ε/32)^2)
    (R : Obs d) :
    6*(∑ a : I, if w a then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T V)
      ≤ 30*(ε/32)^2 + 8*size (comm P R i j T * V)^2 := by
  by_cases bad : ∃ a, w a = false
  · obtain ⟨a,ha⟩ := bad
    let p := sign a i
    let X := part P i p*T*V
    let d0 := size (comm P R i j T * V)^2
    let f (q : Bool) := 15*size (part R j q * X)^2 + 4*d0
    have b : size X^2 ≤ 2*(ε/32)^2 := h a ha
    rw [Finset.mul_sum]
    apply le_trans (b:=∑ z : I, if sign z i = p then f (sign z j) else 0)
    · apply sum_le_sum
      intro z _
      by_cases hz : w z = true
      · simp only [hz,if_true,mul_zero]
        split
        · unfold f d0
          positivity
        · exact le_rfl
      · have hp : sign z i = p := same z a (Bool.eq_false_iff.mpr hz) ha
        rw [if_neg hz,if_pos hp,hp]
        exact blend_le P R i j p _ _ _
    · rw [basket e]
      unfold f
      rw [sum_add_distrib,← Finset.mul_sum,part_total,sum_const,card_univ,
        Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      unfold d0
      linarith only [b]
  · push Not at bad
    have htrue (a : I) : w a = true := by cases e : w a <;> simp_all
    simp only [htrue,if_true,sum_const_zero,mul_zero]
    positivity

#print axioms part_bound
#print axioms column
end
end MIPStar.Connes.Phase3Weft
