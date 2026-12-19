import Connes.Phase3Gap.BayBoard
import Connes.Phase3Weft.Column

/-! The two labels may address different coordinates from the two
measurements. Reindex by the reported bits before charging both orders. -/
namespace MIPStar.Connes.Phase3Gap.Fork
open Square Matrix AltPort Finset Weft Phase3Weft
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {P R : Obs d} {Q : Obs k} {ε : ℝ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

theorem total (P Q : Obs d) (l r : J) {j k : J} (h : j ≠ k) :
    ∑ a : I, (part Q r (sign a k) * part P l (sign a j))ᴴ *
      (part Q r (sign a k) * part P l (sign a j)) = 1 := by
  let f : Bool × Bool → M d := fun t =>
    (part Q r t.2 * part P l t.1)ᴴ * (part Q r t.2 * part P l t.1)
  change ∑ a : I, f (twoBits h a) = 1
  rw [(twoBits h).sum_comp f,Fintype.sum_prod_type,← part_sum P l]
  apply Finset.sum_congr rfl
  intro v _
  have A : (part P l v)ᴴ = part P l v := (part_proj _ _ _).2
  have B (w : Bool) : (part Q r w)ᴴ * part Q r w = part Q r w := by
    rw [show (part Q r w)ᴴ = part Q r w from (part_proj _ _ _).2]
    exact (part_proj _ _ _).1
  dsimp only [f]
  simp_rw [conjTranspose_mul,A,← Matrix.mul_assoc,
    Matrix.mul_assoc (part P l v) (part Q r _)ᴴ (part Q r _),B]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,part_sum,Matrix.mul_one]
  exact (part_proj _ _ _).1

theorem cost {i j : J} (l r : J) (e : i ≠ j) (V : M k) (w : I → Bool)
    (same : ∀ a b, w a = false → w b = false → sign a i = sign b i)
    (h : ∀ a, w a = false → size (part P l (sign a i)*T*V)^2 ≤ 2*(ε/32)^2)
    (R : Obs d) :
    6*(∑ a : I, if w a then 0 else blend (part P l (sign a i)) (part R r (sign a j)) T V)
      ≤ 30*(ε/32)^2 + 8*size (comm P R l r T * V)^2 := by
  by_cases bad : ∃ a, w a = false
  · obtain ⟨a,ha⟩ := bad
    let p := sign a i
    let X := part P l p*T*V
    let d0 := size (comm P R l r T * V)^2
    let f (q : Bool) := 15*size (part R r q * X)^2 + 4*d0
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
        exact blend_le P R l r p _ _ _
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

theorem mass (P R : Obs d) (l r : J) {i j : J} (e : i ≠ j) (T : Rect d k) (V : M k) :
    (∑ a : I, size (part R r (sign a j) * part P l (sign a i)*T*V)^2) = size (T*V)^2 := by
  let f : Bool × Bool → ℝ := fun u => size (part R r u.2*(part P l u.1*(T*V)))^2
  simp only [Matrix.mul_assoc]
  change ∑ a : I, f (twoBits e a) = _
  rw [(twoBits e).sum_comp f,Fintype.sum_prod_type]
  simp only [f,part_total]

theorem whole (P R : Obs d) (l r : J) {i j : J} (e : i ≠ j) (T : Rect d k) (V : M k) :
    (∑ a : I, blend (part P l (sign a i)) (part R r (sign a j)) T V) = size (T*V)^2 := by
  simp only [blend,← Finset.sum_div,sum_add_distrib,mass P R l r e,mass R P r l e.symm]
  ring

theorem budget {i j : J} (l r : J) (e : i ≠ j) (V : M k) (w : I → Bool)
    (onlyBit : ∀ a b, sign a i = sign b i → w a = w b)
    (h : ∀ a, w a = false → size (part P l (sign a i)*T*V)^2 ≤ 2*(ε/32)^2) (R : Obs d) :
    6*(∑ a : I, if w a then 0 else blend (part P l (sign a i)) (part R r (sign a j)) T V)
      ≤ 30*(ε/32)^2 + 8*size (comm P R l r T * V)^2 := by
  by_cases ok : ∃ a, w a = true
  · obtain ⟨a,ha⟩ := ok
    refine cost l r e V w ?_ h R
    intro x y hx hy
    have nx : sign x i ≠ sign a i := fun d => Bool.false_ne_true (hx.symm.trans ((onlyBit _ _ d).trans ha))
    have ny : sign y i ≠ sign a i := fun d => Bool.false_ne_true (hy.symm.trans ((onlyBit _ _ d).trans ha))
    revert nx ny
    cases sign x i <;> cases sign y i <;> cases sign a i <;> decide
  · have hw (a : I) : w a = false := Bool.eq_false_iff.mpr fun d => ok ⟨a,d⟩
    have b (p : Bool) : size (part P l p * (T*V))^2 ≤ 2*(ε/32)^2 := by
      obtain ⟨a,ha⟩ := (twoBits e).surjective (p,true)
      have v : sign a i = p := congrArg Prod.fst ha
      rw [← Matrix.mul_assoc,← v]
      exact h a (hw a)
    simp only [hw, Bool.false_eq_true,if_false,whole P R l r e]
    have q := part_total P l (T*V)
    rw [Fintype.sum_bool] at q
    linarith only [q,b true,b false,sq_nonneg (ε/32),sq_nonneg (size (comm P R l r T * V))]

#print axioms total
#print axioms budget
end
end MIPStar.Connes.Phase3Gap.Fork
