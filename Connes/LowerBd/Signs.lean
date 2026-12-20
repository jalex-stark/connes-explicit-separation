import Connes.LowerBd.Square

/-!
# Four binary measurements

The state vector is fixed throughout. Flipping one sign negates the corresponding
observable, even for a two-outcome POVM that is far from projective.
-/

namespace MIPStar.LowerBd.Four
noncomputable section
open Finset

/-- One proposed answer for each of four positions. -/
abbrev Signs := Fin 4 → Fin 2

/-- Toggle just the answer at position i. -/
def toggle (i : Fin 4) (s : Signs) : Signs := fun j => if j = i then 1 - s j else s j

theorem toggle_inv (i : Fin 4) : Function.Involutive (toggle i) := by
  intro s
  funext j
  by_cases h : j = i
  · simp only [toggle, h, ite_true, sub_sub_cancel]
  · simp only [toggle, h, ite_false]

theorem sum_toggle (i : Fin 4) (f : Signs → ℝ) : ∑ s, f (toggle i s) = ∑ s, f s :=
  Equiv.sum_comp ((toggle_inv i).toPerm _) f

theorem cancel_sign (i : Fin 4) (f : Signs → ℝ) (h : ∀ s, f (toggle i s) = -f s) :
    ∑ s, f s = 0 := by
  have e := sum_toggle i f
  simp only [h, sum_neg_distrib] at e
  linarith only [e]

/-- The three positions distinct from i. -/
def rest (i : Fin 4) : Finset (Fin 4) := univ.erase i

theorem rest_size (i : Fin 4) : (rest i).card = 3 := by
  rw [rest, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

theorem split {E : Type*} [AddCommMonoid E] (f : Fin 4 → E) (i : Fin 4) :
    ∑ j, f j = (∑ j ∈ rest i, f j) + f i :=
  (sum_erase_add _ _ (mem_univ i)).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A list of four binary measurements on the given space. -/
abbrev Family (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] := Fin 4 → Row (Fin 2) H

variable (A : Family H)

/-- Sign matching the proposed answer. -/
def obs (s : Signs) (i : Fin 4) : H →L[ℂ] H := signed ((A i).op (s i))

theorem obs_same (s : Signs) {i j : Fin 4} (h : j ≠ i) :
    obs A (toggle i s) j = obs A s j := by simp only [obs, toggle, h, ite_false]

theorem obs_toggle (s : Signs) (i : Fin 4) :
    obs A (toggle i s) i = -obs A s i := by
  have ht := (A i).total
  rw [Fin.sum_univ_two] at ht
  simp only [obs, toggle, ite_true, signed]
  generalize s i = b
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · rw [show (1:Fin 2) - 0 = 1 by decide, ← ht]
    abel
  · rw [show (1:Fin 2) - 1 = 0 by decide, ← ht]
    abel

theorem obs_good (s : Signs) (i : Fin 4) : Good 1 (obs A s i) :=
  signed_good ((A i).effect _) positive_one (Commute.one_right _)

/-- The signed sum applied to a vector. -/
def full (s : Signs) (u : H) : H := ∑ i, obs A s i u

/-- Omit the distinguished coordinate. -/
def tail (s : Signs) (i : Fin 4) (u : H) : H := ∑ j ∈ rest i, obs A s j u

theorem full_eq (s : Signs) (i : Fin 4) (u : H) :
    full A s u = tail A s i u + obs A s i u := split _ i

theorem tail_toggle (s : Signs) (i : Fin 4) (u : H) :
    tail A (toggle i s) i u = tail A s i u := by
  apply sum_congr rfl
  intro j hj
  rw [obs_same A s (mem_erase.mp hj).1]

theorem full_toggle (s : Signs) (i : Fin 4) (u : H) :
    full A (toggle i s) u = tail A s i u - obs A s i u := by
  rw [full_eq A _ i, tail_toggle, obs_toggle, ContinuousLinearMap.neg_apply, sub_eq_add_neg]

theorem tail_sub (s : Signs) (i : Fin 4) (u v : H) :
    tail A s i (u-v) = tail A s i u - tail A s i v := by
  simp only [tail, map_sub, sum_sub_distrib]

theorem tail_add (s : Signs) (i : Fin 4) (u v : H) :
    tail A s i (u+v) = tail A s i u + tail A s i v := by
  simp only [tail, map_add, sum_add_distrib]

/-- The common vector which every failed outcome locally reproduces. -/
def mainVec (s : Signs) (u : H) : H :=
  (4 : ℂ) • u + (2 : ℂ) • full A s u

/-- A vector for one position. -/
def part (s : Signs) (i : Fin 4) (u : H) : H :=
  u - obs A s i u + tail A s i (u - obs A s i u)

/-- The quadratic residual, also equal to a sum of ordered products. -/
def residual (s : Signs) (u : H) : H := mainVec A s u - ∑ i, part A s i u

theorem main_sub_part (s : Signs) (i : Fin 4) (u : H) :
    mainVec A s u - part A s i u =
      (3 : ℂ) • (u + obs A s i u) + tail A s i (u + obs A s i u) := by
  rw [mainVec, full_eq A s i, part, tail_sub, tail_add]
  module

theorem residual_eq (s : Signs) (u : H) :
    residual A s u = ∑ i, tail A s i (obs A s i u) := by
  have h (i : Fin 4) : part A s i u =
      u + full A s u - (2 : ℂ) • obs A s i u - tail A s i (obs A s i u) := by
    rw [part, tail_sub, full_eq A s i]
    module
  simp only [residual, h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    ← smul_sum, mainVec, full]
  norm_num
  module

end
end MIPStar.LowerBd.Four
