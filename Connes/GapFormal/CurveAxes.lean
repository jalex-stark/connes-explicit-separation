import Connes.GapFormal.Integrand

/-! Dinur/paper/costdirections.tex, an information set. Any 18
distinct directions form a basis. Prove this via the dual root count. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

variable (s : Fin 18 ↪ F)

/-- Send a coordinate vector to its linear combination of the eighteen chosen directions
(sec:directions). -/
def synthesis : Point F →ₗ[F] Point F where
  toFun z := ∑ i, z i • direction (s i)
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' x y := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

/-- The images of the coordinate basis vectors are the selected curve directions
(sec:directions). -/
lemma column (i : Fin 18) :
    synthesis s (Pi.single i 1) = direction (s i) := by
  simp [synthesis,Pi.single_apply,ite_smul]

variable [Fintype F]
/-- Eighteen distinct direction parameters give an invertible synthesis map (sec:directions). -/
theorem bijective : Function.Bijective (synthesis s) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨LinearMap.dualMap_injective_iff.mp ?_,rfl⟩
  intro f g h
  by_contra ne
  have z : univ.image s ⊆ univ.filter (fun t => (f-g) (direction t) = 0) := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    apply mem_filter.mpr
    rw [LinearMap.sub_apply,sub_eq_zero,← column]
    exact ⟨mem_univ _,LinearMap.congr_fun h (Pi.single i 1)⟩
  have m := (card_le_card z).trans (Curve.roots _ (sub_ne_zero.mpr ne))
  rw [card_image_of_injective _ s.injective,card_univ,Fintype.card_fin] at m
  omega

/-- Linear coordinate chart determined by the selected directions (sec:directions). -/
def chart : Chart F := LinearEquiv.ofBijective (synthesis s) (bijective s)

/-- Varying one chart coordinate traces the associated line (sec:directions). -/
lemma patch (z : Point F) (j : Fin 18) (t : F) :
    chart s (Function.update z j t) =
      chart s (Function.update z j 0) + t • direction (s j) := by
  have e : Function.update z j t = Function.update z j 0 + t • (Pi.single j 1 : Point F) := by
    funext i
    by_cases h : i = j
    · subst i; simp
    · simp [h,Function.update_of_ne]
  rw [e,map_add,map_smul,show chart s (Pi.single j 1) = _ from column s j]

/-- A legal function has degree at most fourteen on every line in a curve direction
(sec:directions). -/
def Legal (f : Point F → F) : Prop :=
  ∀ (x : Point F) (d : F), Degree 14 (fun t => f (x+t • direction d))

/-- Legal functions have individual degree at most fourteen in the chart (sec:directions). -/
theorem coordinates {f : Point F → F} (h : Legal f) :
    Individual 14 (fun z => f (chart s z)) := by
  intro j z
  have b := h (chart s (Function.update z j 0)) (s j)
  convert b using 1
  funext t
  exact congrArg f (patch s z j t)

#print axioms bijective
#print axioms coordinates
end MIPStar.GapFormal.ScalePrice.Codes
