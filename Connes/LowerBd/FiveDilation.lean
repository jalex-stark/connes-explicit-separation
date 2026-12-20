import Connes.LowerBd.FiveSigns
import Connes.LowerBd.Square

/-!
# A joint reflection dilation for arbitrary binary POVMs

Use the form of each Bob effect on each defect space. Degenerate forms are
allowed, so no quotient by a nullspace or functional calculus is needed.
-/

namespace MIPStar.LowerBd.Five
noncomputable section
open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A single additional copy for each question. -/
abbrev Space (H : Type*) := H × (J → H)

/-- Include the original space into the dilation. -/
def start (u : H) : Space H := (u, 0)

variable (A : J → H →L[ℂ] H) {T : H →L[ℂ] H}

/-- Reflection on the original and jth components only. -/
def reflect (j : J) (x : Space H) : Space H :=
  (A j x.1 + x.2 j - A j (A j (x.2 j)),
    fun k => if k = j then x.1 - A j (x.2 j) else x.2 k)

theorem reflect_inv (j : J) (x : Space H) : reflect A j (reflect A j x) = x := by
  apply Prod.ext
  · simp only [reflect, if_true, map_sub, map_add]
    abel
  · funext k
    by_cases hk : k = j
    · simp only [reflect, hk, if_true, map_sub]
      abel
    · simp only [reflect, hk, if_false]

theorem reflect_neg (j : J) (x : Space H) : reflect A j (-x) = - reflect A j x := by
  apply Prod.ext
  · simp only [reflect, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, map_neg]
    abel
  · funext k
    simp only [reflect, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, map_neg]
    split <;> abel

theorem reflect_sub (j : J) (x y : Space H) :
    reflect A j (x-y) = reflect A j x - reflect A j y := by
  apply Prod.ext
  · simp only [reflect, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, map_sub]
    abel
  · funext k
    simp only [reflect, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, map_sub]
    split <;> abel

/-- The same reflections work on all positive forms under consideration. -/
def letters : Letters (Space H) := ⟨reflect A, reflect_inv A, reflect_neg A⟩

/-- Form on an auxiliary copy. -/
def defect (T B : H →L[ℂ] H) (x y : H) : ℝ := bil T x y - bil T (B x) (B y)

theorem bil_add_left (T : H →L[ℂ] H) (x y z : H) :
    bil T (x+y) z = bil T x z + bil T y z := by
  simp only [bil, inner_add_left, Complex.add_re]

theorem bil_sub_left (T : H →L[ℂ] H) (x y z : H) :
    bil T (x-y) z = bil T x z - bil T y z := by
  simp only [bil, inner_sub_left, Complex.sub_re]

/-- Direct sum of the original form and the five defects. -/
def extended (ht : T.IsPositive) (hg : ∀ j, Good T (A j)) : Form (Space H) where
  b x y := bil T x.1 y.1 + ∑ j, defect T (A j) (x.2 j) (y.2 j)
  symm x y := by
    refine congrArg₂ (· + ·) (bil_symm ht _ _) (sum_congr rfl fun j _ => ?_)
    exact congrArg₂ (· - ·) (bil_symm ht _ _) (bil_symm ht _ _)
  add x y z := by
    have h (j : J) : defect T (A j) (x.2 j + y.2 j) (z.2 j) =
        defect T (A j) (x.2 j) (z.2 j) + defect T (A j) (y.2 j) (z.2 j) := by
      rw [defect, defect, defect, map_add, bil_add_left, bil_add_left]
      ring
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h, sum_add_distrib, bil_add_left]
    ring
  pos x := add_nonneg (sq_pos ht _) (sum_nonneg fun j _ =>
    sub_nonneg.mpr ((hg j).contract _))

theorem block_symm {B : H →L[ℂ] H} (hg : Good T B) (x y v w : H) :
    bil T (B x + v - B (B v)) y + defect T B (x - B v) w =
    bil T x (B y + w - B (B w)) + defect T B v (y - B w) := by
  simp only [defect, map_sub, bil_sub, bil_sub_left, bil_add, bil_add_left, hg.symm]
  ring

theorem extended_symm (ht : T.IsPositive) (hg : ∀ j, Good T (A j)) :
    Sym (extended A ht hg) (letters A) := by
  intro j x y
  have hj := mem_univ j
  simp only [extended, letters, reflect]
  rw [← add_sum_erase _ _ hj, ← add_sum_erase _ (fun k =>
    defect T (A k) (x.2 k) (if k = j then y.1 - A j (y.2 j) else y.2 k)) hj]
  simp only [ite_true, ← add_assoc]
  refine congrArg₂ (· + ·) (block_symm (hg j) _ _ _ _) (sum_congr rfl fun k hk => ?_)
  simp only [if_neg (mem_erase.mp hk).1]

theorem extended_start (ht : T.IsPositive) (hg : ∀ j, Good T (A j)) (u : H) (y : Space H) :
    (extended A ht hg).b (start u) y = bil T u y.1 := by
  simp [extended, start, defect, bil]

theorem extended_total {D : Type*} [Fintype D] [CompleteSpace H] (R : Row D H)
    (h : ∀ d j, Good (R.op d) (A j)) (e : ∀ j, Good 1 (A j)) (x y : Space H) :
    ∑ d, (extended A (R.pos d) (h d)).b x y = (extended A positive_one e).b x y := by
  simp only [extended, sum_add_distrib, sum_bil_op, R.total]
  rw [sum_comm]
  simp only [defect, sum_sub_distrib, sum_bil_op, R.total]

variable [CompleteSpace H]

/-- A binary measurement's first observable is the negative of its second. -/
theorem other (R : Row (Fin 2) H) : signed (R.op 1) = -signed (R.op 0) := by
  have h := R.total
  rw [Fin.sum_univ_two] at h
  unfold signed
  rw [← h]
  abel

/-- The family before choices of signs. -/
def family (P : J → Row (Fin 2) H) (j : J) := signed ((P j).op 0)

variable (P : J → Row (Fin 2) H)

theorem on_start (s : Signs) (j : J) (u : H) :
    (((letters (family P)).sign s).op j (start u)).1 = signed ((P j).op (s j)) u := by
  have e : s j = 0 ∨ s j = 1 := by omega
  rcases e with e | e <;> simp [Letters.sign, letters, reflect, start, family, e, other]

/-- The dilated error norm is exactly four times the joint probability. -/
theorem start_cost (ht : T.IsPositive) (hc : ∀ j a, Commute ((P j).op a) T)
    (hg : ∀ j, Good T (family P j)) (s : Signs) (j : J) (u : H) :
    let F := extended (family P) ht hg
    let x := ((letters (family P)).sign s).op j (start u)
    F.b (start u + x) (start u + x) = 4 * sq ((P j).op (s j) * T) u := by
  dsimp only
  have he : bil T u ((P j).op (s j) u) = sq ((P j).op (s j)*T) u := by
    rw [(hc j (s j)).eq]
    rfl
  have hi := ((extended_symm (family P) ht hg).sign s).iso [j] (start u)
  rw [act, act] at hi
  rw [Form.add, Form.add', Form.add', hi,
    Form.symm _ (((letters (family P)).sign s).op j (start u)) (start u),
    extended_start, extended_start, on_start, signed_apply, bil_sub, bil_add, he]
  simp only [start]
  ring

end
end MIPStar.LowerBd.Five
