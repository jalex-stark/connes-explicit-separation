import Connes.Dinur.BridgeFourier.Characters

/-! Exact incidence for a fixed nonzero covector and a uniform surjection.
Transitivity follows from a rank-one linear change of variables. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFourier
open Finset Module
open scoped Classical

abbrev Onto (K Y W : Type) [Field K] [AddCommGroup Y] [Module K Y]
    [AddCommGroup W] [Module K W] :=
  {T : Y →ₗ[K] W // Function.Surjective T}

def rate (Y W : Type) [Fintype Y] [Fintype W] : ℝ :=
  (Fintype.card W - 1 : ℝ) / (Fintype.card Y - 1 : ℝ)

variable {K Y W : Type} [Field K] [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

namespace Onto

def covers (T : Onto K Y W) (a : Dual K Y) : Prop := ∃ b : Dual K W, T.val.dualMap b = a

lemma common_point {a b : Dual K Y} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x, a x = 1 ∧ b x ≠ 0 := by
  obtain ⟨x,hx⟩ := form_one a ha
  obtain ⟨y,hy⟩ := form_one b hb
  by_cases h : b x = 0
  · by_cases k : a y = 0
    · exact ⟨x+y, by simp [hx,k], by simp [h,hy]⟩
    · exact ⟨(a y)⁻¹ • y, by simp [k], by simp [k,hy]⟩
  · exact ⟨x,hx,h⟩

/-- A linear automorphism transporting any specified nonzero covector to another. -/
lemma transitive [Finite Y] {a b : Dual K Y} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e : Y ≃ₗ[K] Y, e.toLinearMap.dualMap a = b := by
  obtain ⟨x,hx,hbx⟩ := common_point ha hb
  let L : Y →ₗ[K] Y := LinearMap.id + (b-a).smulRight x
  have hl (z : Y) : L z = z + (b z - a z) • x := rfl
  have he (z : Y) : a (L z) = b z := by simp [hl, hx]
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro z hz
    have hzb : b z = 0 := by rw [← he, hz, map_zero]
    have hza : a z = 0 := by
      have h := congrArg b hz
      simpa [hl,hzb,hbx] using h
    simpa [hl,hza,hzb] using hz
  exact ⟨LinearEquiv.ofBijective L hi.bijective_of_finite, LinearMap.ext he⟩

def pre (e : Y ≃ₗ[K] Y) (T : Onto K Y W) : Onto K Y W :=
  ⟨T.val.comp e.toLinearMap, T.property.comp e.surjective⟩

def perm (e : Y ≃ₗ[K] Y) : Equiv.Perm (Onto K Y W) where
  toFun := pre e
  invFun := pre e.symm
  left_inv T := Subtype.ext (LinearMap.ext fun y => by simp [pre])
  right_inv T := Subtype.ext (LinearMap.ext fun y => by simp [pre])

lemma pre_covers (e : Y ≃ₗ[K] Y) (T : Onto K Y W) (a : Dual K Y) :
    (pre e T).covers (e.toLinearMap.dualMap a) ↔ T.covers a := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b, LinearMap.ext fun y => ?_⟩
    simpa [pre] using LinearMap.congr_fun h (e.symm y)
  · rintro ⟨b,rfl⟩
    exact ⟨b,rfl⟩

lemma same_mass [Finite Y] [Fintype (Onto K Y W)] {a b : Dual K Y} (ha : a ≠ 0) (hb : b ≠ 0) :
    mean (fun T : Onto K Y W => bit (T.covers a)) =
      mean (fun T : Onto K Y W => bit (T.covers b)) := by
  obtain ⟨e, he⟩ := transitive ha hb
  rw [← he, ← mean_equiv (perm e) (fun T : Onto K Y W => bit (T.covers (e.toLinearMap.dualMap a)))]
  exact congrArg mean (funext fun T => congrArg bit (propext (pre_covers e T a)).symm)

lemma coverage [Fintype W] [Fintype (Dual K Y)] (T : Onto K Y W) :
    (∑ a, bit (T.covers a)) = (Fintype.card W : ℝ) := by
  letI := dualEnum K W
  have inj := LinearMap.dualMap_injective_of_surjective T.property
  have h (a : Dual K Y) : bit (T.covers a) = ∑ b : Dual K W, bit (T.val.dualMap b = a) := by
    by_cases ha : T.covers a
    · rw [bit_true ha]
      obtain ⟨b,rfl⟩ := ha
      simp [bit, inj.eq_iff]
    · rw [bit_false ha]
      exact (sum_eq_zero (fun b _ => bit_false fun h => ha ⟨b,h⟩)).symm
  simp_rw [h]
  rw [sum_comm]
  simp [bit, dual_card]

/-- This is the exact incidence, including all rank defects of the exposure.
The random object here is the surjection only. -/
theorem incidence [Fintype Y] [Fintype W] [Fintype (Onto K Y W)] [Nonempty (Onto K Y W)]
    {a : Dual K Y} (ha : a ≠ 0) :
    mean (fun T : Onto K Y W => bit (T.covers a)) = rate Y W := by
  letI := dualEnum K Y
  let f (b : Dual K Y) := mean (fun T : Onto K Y W => bit (T.covers b))
  have hz : f 0 = 1 := by
    have h (T : Onto K Y W) : T.covers 0 := ⟨0, map_zero _⟩
    simp [f, h]
  have ht : (∑ b, f b) = (Fintype.card W : ℝ) := by
    unfold f
    rw [← mean_sum]
    simp_rw [coverage, mean_const]
  have he : (∑ b, f b) = 1 + ((Fintype.card Y : ℝ) - 1) * f a := by
    calc
      _ = ∑ b : Dual K Y, (f a + if b = 0 then 1 - f a else 0) := by
        refine sum_congr rfl fun b _ => ?_
        by_cases h : b = 0
        · simp [h,hz]
        · rw [if_neg h, add_zero]
          exact same_mass h ha
      _ = _ := by simp [sum_add_distrib, dual_card]; ring
  obtain ⟨y,hy⟩ := form_one a ha
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  haveI : Nontrivial Y := ⟨⟨y,0,hy0⟩⟩
  have hcard : (1 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.one_lt_card
  change f a = _
  unfold rate
  rw [eq_div_iff (sub_ne_zero.mpr hcard.ne')]
  linarith
end Onto

#print axioms Onto.transitive
#print axioms Onto.incidence
end MIPStar.Connes.Dinur.BridgeFourier
