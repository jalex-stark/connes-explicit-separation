import Connes.Dinur.BridgeFourier.Average

/-! Orthogonal sign systems, with frequency zero distinguished. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFourier
open Finset
open scoped Classical

/-- A square, unnormalized real Fourier transform. -/
structure Frame (X I : Type) [Fintype X] [Fintype I] [Zero I] where
  sign : I → X → ℝ
  zero : ∀ x, sign 0 x = 1
  orth : ∀ i j, mean (fun x => sign i x * sign j x) = bit (i = j)
  resolve : ∀ x y, (∑ i, sign i x * sign i y) = Fintype.card X * bit (x = y)

namespace Frame
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Zero I] [Zero J]
    (A : Frame X I) (B : Frame Y J)

def coeff (f : X → ℝ) (i : I) : ℝ := mean (fun x => f x * A.sign i x)

lemma coeff_zero (f : X → ℝ) : A.coeff f 0 = mean f := by simp [coeff, A.zero]

lemma inversion [Nonempty X] (f : X → ℝ) (x : X) :
    (∑ i, A.coeff f i * A.sign i x) = f x := by
  calc
    _ = mean (fun y => f y * ∑ i, A.sign i y * A.sign i x) := by
      simp_rw [mul_sum, mean_sum, ← mul_assoc, mean_mul_const, coeff]
    _ = _ := by
      simp_rw [A.resolve]
      simp only [mean, bit, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
      field_simp [card_pos.ne']

lemma parseval [Nonempty X] (f : X → ℝ) :
    (∑ i, A.coeff f i ^ 2) = mean (fun x => f x ^ 2) := by
  calc
    _ = mean (fun x => ∑ i, A.coeff f i * (f x * A.sign i x)) := by
      rw [mean_sum]
      simp_rw [mean_const_mul, coeff, sq]
    _ = mean (fun x => f x * ∑ i, A.coeff f i * A.sign i x) := by
      simp_rw [mul_sum, mul_left_comm (f _) (A.coeff f _)]
    _ = _ := by simp_rw [A.inversion, sq]

/-- Energy at a frequency after removing the constant term. -/
def centered (f : X → ℝ) (i : I) : ℝ := if i = 0 then 0 else A.coeff f i ^ 2

lemma variance_eq [Nonempty X] (f : X → ℝ) :
    (∑ i, A.centered f i) = variance f := by
  calc
    _ = ∑ i, (A.coeff f i ^ 2 - if i = 0 then A.coeff f 0 ^ 2 else 0) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = 0 <;> simp [centered, hi]
    _ = _ := by simp [sum_sub_distrib, A.parseval, A.coeff_zero, variance]

lemma coeff_average {Ω : Type} [Fintype Ω] (g : Ω → X → ℝ) (i : I) :
    A.coeff (fun x => mean (fun o => g o x)) i = mean (fun o => A.coeff (g o) i) := by
  unfold coeff
  simp_rw [← mean_mul_const]
  exact mean_comm _

omit [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Zero I] [Zero J] in
lemma bit_prod (x y : X × Y) : bit (x = y) = bit (x.1 = y.1) * bit (x.2 = y.2) := by
  by_cases h : x.1 = y.1
  · by_cases k : x.2 = y.2
    · simp [Prod.ext h k]
    · simp [h, k, show x ≠ y from fun e => k (congrArg Prod.snd e)]
  · simp [h, show x ≠ y from fun e => h (congrArg Prod.fst e)]

/-- Tensor products include the case of distinct finite fields. -/
def prod : Frame (X × Y) (I × J) where
  sign k z := A.sign k.1 z.1 * B.sign k.2 z.2
  zero z := by
    change A.sign 0 z.1 * B.sign 0 z.2 = 1
    rw [A.zero, B.zero, one_mul]
  orth k l := by
    simp_rw [mul_mul_mul_comm (A.sign k.1 _) (B.sign k.2 _)
      (A.sign l.1 _) (B.sign l.2 _)]
    rw [mean_separate (fun x => A.sign k.1 x * A.sign l.1 x)
      (fun y => B.sign k.2 y * B.sign l.2 y), A.orth, B.orth, bit_prod]
  resolve z w := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_mul_mul_comm (A.sign _ z.1) (B.sign _ z.2) (A.sign _ w.1) (B.sign _ w.2)]
    simp_rw [← mul_sum, ← sum_mul, A.resolve, B.resolve]
    rw [Fintype.card_prod, Nat.cast_mul, bit_prod z w]
    ring

end Frame
end MIPStar.Connes.Dinur.BridgeFourier
