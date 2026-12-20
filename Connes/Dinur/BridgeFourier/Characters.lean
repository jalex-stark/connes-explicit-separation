import Connes.Dinur.BridgeFourier.Contract
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-! Binary additive characters on arbitrary finite vector spaces in characteristic two.
A single nonzero binary coordinate suffices in place of the field trace. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFourier
open Finset Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Select a binary coordinate sending one to one. -/
theorem exists_coordinate (K : Type) [Field K] [CharP K 2] :
    ∃ c : K →+ ZMod 2, c 1 = 1 := by
  letI := ZMod.algebra K 2
  obtain ⟨c, hc⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero : (1 : K) ≠ 0)
  exact ⟨c.toAddMonoidHom, hc⟩

def bsign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma bsign_sub (a b : ZMod 2) : bsign (a - b) = bsign a * bsign b := by
  have cases : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases cases a with rfl | rfl <;> rcases cases b with rfl | rfl <;>
    simp [bsign]

lemma form_one (f : Dual K V) (hf : f ≠ 0) : ∃ x, f x = 1 := by
  have he : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨x, hx⟩ := he
  exact ⟨(f x)⁻¹ • x, by simp [hx]⟩

/-- Purely local enumeration of finite duals. -/
def dualEnum (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Fintype V] :
    Fintype (Dual K V) :=
  Fintype.ofEquiv V (Module.Basis.ofVectorSpace K V).toDualEquiv.toEquiv

lemma dual_card (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    [Fintype (Dual K V)] : Fintype.card (Dual K V) = Fintype.card V :=
  Fintype.card_congr (Module.Basis.ofVectorSpace K V).toDualEquiv.symm.toEquiv

section phase
variable [CharP K 2]

def phase (x : K) : ℝ := bsign ((exists_coordinate K).choose x)

@[simp] lemma phase_zero : phase (0 : K) = 1 := by simp [phase, bsign]

@[simp] lemma phase_one : phase (1 : K) = -1 := by
  simp [phase, bsign, (exists_coordinate K).choose_spec]

lemma phase_sub (x y : K) : phase (x - y) = phase x * phase y := by
  simp only [phase, map_sub, bsign_sub]

/-- Translation against a nonzero dual vector flips the sign. -/
lemma phase_sum [Fintype V] (f : Dual K V) :
    (∑ v, phase (f v)) = Fintype.card V * bit (f = 0) := by
  by_cases h : f = 0
  · simp [h]
  obtain ⟨x, hx⟩ := form_one f h
  have he := (Equiv.subRight x).sum_comp (fun v => phase (f v))
  simp only [Equiv.subRight_apply, map_sub, phase_sub, hx, phase_one,
    mul_neg, mul_one, sum_neg_distrib] at he
  rw [bit_false h, mul_zero]
  linarith

/-- The Fourier system on a finite K-space. -/
def walsh (K V : Type) [Field K] [CharP K 2] [AddCommGroup V] [Module K V] [Fintype V]
    [Fintype (Dual K V)] : Frame V (Dual K V) where
  sign i x := phase (i x)
  zero x := by simp
  orth i j := by
    unfold mean
    simp_rw [← phase_sub, ← LinearMap.sub_apply]
    rw [phase_sum, sub_eq_zero, ← mul_assoc, inv_mul_cancel₀ card_pos.ne', one_mul]
  resolve x y := by
    have he : Dual.eval K V (x - y) = 0 ↔ x = y := by
      constructor
      · intro h
        by_contra hn
        obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr hn)
        exact one_ne_zero (hf.symm.trans (LinearMap.congr_fun h f))
      · rintro rfl
        simp
    simp_rw [← phase_sub, ← map_sub]
    exact (phase_sum (Dual.eval K V (x - y))).trans (by rw [dual_card, he])

def linearProbe [Fintype V] [Fintype W] [Fintype (Dual K V)] [Fintype (Dual K W)]
    (f : V →ₗ[K] W) (h : Function.Surjective f) : Probe (walsh K W) (walsh K V) where
  apply := f
  freq := f.dualMap
  inj := LinearMap.dualMap_injective_of_surjective h
  zero := map_zero _
  char _ _ := rfl
end phase

#print axioms walsh
#print axioms linearProbe
end MIPStar.Connes.Dinur.BridgeFourier
