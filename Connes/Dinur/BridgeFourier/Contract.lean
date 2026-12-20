import Connes.Dinur.BridgeFourier.Frame

/-! The Fourier argument at finite sums. A probe embeds frequencies. Its support is
estimated only at a fixed nonzero output frequency. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFourier
open Finset
open scoped Classical

variable {X I Y J : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype J] [Zero I] [Zero J]

structure Probe (A : Frame X I) (B : Frame Y J) where
  apply : Y → X
  freq : I → J
  inj : Function.Injective freq
  zero : freq 0 = 0
  char : ∀ i y, A.sign i (apply y) = B.sign (freq i) y

namespace Probe
variable {A : Frame X I} {B : Frame Y J} (P : Probe A B)

def hits (j : J) : Prop := ∃ i, P.freq i = j

lemma coeff_pull [Nonempty X] (f : X → ℝ) (j : J) :
    B.coeff (fun y => f (P.apply y)) j = ∑ i, A.coeff f i * bit (P.freq i = j) := by
  calc
    _ = mean (fun y => (∑ i, A.coeff f i * B.sign (P.freq i) y) * B.sign j y) := by
      simp_rw [← P.char, A.inversion]
      rfl
    _ = _ := by simp_rw [sum_mul, mul_assoc, mean_sum, mean_const_mul, B.orth]

lemma coeff_zero_of_miss [Nonempty X] (f : X → ℝ) (j : J) (h : ¬P.hits j) :
    B.coeff (fun y => f (P.apply y)) j = 0 := by
  rw [P.coeff_pull]
  exact sum_eq_zero fun i _ => by rw [bit_false (fun hi => h ⟨i, hi⟩), mul_zero]

lemma mean_pull [Nonempty X] (f : X → ℝ) : mean (fun y => f (P.apply y)) = mean f := by
  have he (i : I) : P.freq i = 0 ↔ i = 0 := by
    rw [← P.zero, P.inj.eq_iff]
  rw [← B.coeff_zero, P.coeff_pull]
  simp [bit, he, A.coeff_zero]

lemma variance_pull [Nonempty X] (f : X → ℝ) :
    variance (fun y => f (P.apply y)) = variance f := by
  unfold variance
  rw [P.mean_pull f, P.mean_pull (fun x => f x ^ 2)]

variable {Ω : Type} [Fintype Ω] (p : Ω → Probe A B)

/-- The exposure matrices are the argument of this function. Only the
surjections are averaged here. -/
def inspect (f : X → ℝ) (y : Y) := mean (fun o => f ((p o).apply y))

def Incidence (δ : ℝ) : Prop :=
  ∀ j, j ≠ 0 → mean (fun o => bit ((p o).hits j)) ≤ δ

theorem contract [Nonempty X] [Nonempty Y] [Nonempty Ω] (f : X → ℝ)
    {δ : ℝ} (inc : Incidence p δ) :
    mean (inspect p f) = mean f ∧ variance (inspect p f) ≤ δ * variance f := by
  let g := fun o y => f ((p o).apply y)
  have hm (o : Ω) : mean (g o) = mean f := (p o).mean_pull f
  have hv (o : Ω) : variance (g o) = variance f := (p o).variance_pull f
  constructor
  · change mean (fun y => mean (fun o => g o y)) = mean f
    rw [mean_comm]
    simp only [hm, mean_const]
  have hs (j : J) :
      B.centered (inspect p f) j ≤ δ * mean (fun o => B.centered (g o) j) := by
    by_cases hj : j = 0
    · simp [hj, Frame.centered]
    simp only [Frame.centered, if_neg hj]
    change B.coeff (fun y => mean (fun o => g o y)) j ^ 2 ≤ _
    rw [B.coeff_average]
    exact support_bound _ _ δ (fun o h => (p o).coeff_zero_of_miss f j h) (inc j hj)
  rw [← B.variance_eq]
  refine le_trans (sum_le_sum (fun j _ => hs j)) (le_of_eq ?_)
  rw [← mul_sum, ← mean_sum]
  simp_rw [B.variance_eq, hv, mean_const]

section tensor
variable {X' I' Y' J' Ω' : Type}
    [Fintype X'] [Fintype I'] [Fintype Y'] [Fintype J'] [Fintype Ω'] [Zero I'] [Zero J']
    {A' : Frame X' I'} {B' : Frame Y' J'}

def prod (Q : Probe A' B') : Probe (A.prod A') (B.prod B') where
  apply y := (P.apply y.1, Q.apply y.2)
  freq i := (P.freq i.1, Q.freq i.2)
  inj := fun _ _ h => Prod.ext (P.inj (congrArg Prod.fst h)) (Q.inj (congrArg Prod.snd h))
  zero := Prod.ext P.zero Q.zero
  char i y := congrArg₂ (· * ·) (P.char i.1 y.1) (Q.char i.2 y.2)

lemma incidence_prod [Nonempty Ω] [Nonempty Ω'] (q : Ω' → Probe A' B') {δ ε : ℝ}
    (hp : Incidence p δ) (hq : Incidence q ε) :
    Incidence (fun z : Ω × Ω' => (p z.1).prod (q z.2)) (max δ ε) := by
  intro j hj
  by_cases h : j.1 = 0
  · have h' : j.2 ≠ 0 := fun he => hj (Prod.ext h he)
    refine le_trans ?_ (le_max_right δ ε)
    refine le_trans (b := mean (fun z : Ω × Ω' => bit ((q z.2).hits j.2))) ?_ ?_
    · apply mean_mono
      intro z
      exact bit_mono fun ⟨i, hi⟩ => ⟨i.2, congrArg Prod.snd hi⟩
    · rw [mean_prod]
      simp only [mean_const]
      exact hq _ h'
  · refine le_trans ?_ (le_max_left δ ε)
    refine le_trans (b := mean (fun z : Ω × Ω' => bit ((p z.1).hits j.1))) ?_ ?_
    · apply mean_mono
      intro z
      exact bit_mono fun ⟨i, hi⟩ => ⟨i.1, congrArg Prod.fst hi⟩
    · rw [mean_prod]
      simp_rw [mean_const]
      exact hp _ h
end tensor
end Probe

#print axioms Probe.contract
#print axioms Probe.incidence_prod
end MIPStar.Connes.Dinur.BridgeFourier
