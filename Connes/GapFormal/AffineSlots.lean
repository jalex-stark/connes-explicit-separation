import Connes.GapFormal.CurveCov

/-! Dinur/paper/costprices.tex and costreuse.tex. Keep the unrestricted
slope, including zero. Conditional on any specified distinct slots the
two points have the uniform product law. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

/-- Origin and direction vectors of an unrestricted affine batch (sec:prices). -/
abbrev Coord (F : Type) := Point F × Point F
variable (s : Fin 12 ↪ F)
/-- Evaluate the affine pair at a designated slot parameter (sec:prices). -/
def slot (b : Coord F) (i : Fin 12) := b.1 + s i • b.2
/-- Recover the point in a visible batch at one of its twelve slots (sec:prices). -/
def member (b : Batch F) (i : Fin 12) := slot s (b.1,b.2.1) i

/-- The difference of two slots is their scalar separation times the direction (sec:prices). -/
lemma slot_sub (b : Coord F) (i j : Fin 12) :
    slot s b i-slot s b j = (s i-s j) • b.2 := by
  rw [sub_smul]
  simp only [slot,add_sub_add_left_eq_sub]

/-- Two distinct slot values determine the affine pair (sec:prices). -/
lemma slot_inj {i j : Fin 12} (h : i ≠ j) :
    Function.Injective (fun b => (slot s b i,slot s b j)) := by
  intro a b hab
  obtain ⟨u,v⟩ := Prod.mk.inj hab
  have e := congrArg₂ (· - ·) u v
  dsimp only at e
  rw [slot_sub,slot_sub] at e
  have m : a.2 = b.2 := by
    have z := congrArg (fun t : Point F => (s i-s j)⁻¹ • t) e
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr (s.injective.ne h))] using z
  unfold slot at u
  rw [m] at u
  exact Prod.ext (add_right_cancel u) m

variable [Fintype F]

/-- Any designated slot of a uniform affine pair is uniform (sec:prices). -/
theorem one (i : Fin 12) (g : Point F → ℝ) :
    (Draw.uniform (Coord F)).E (fun b => g (slot s b i)) = (Draw.uniform (Point F)).E g := by
  rw [uniform_prod,Draw.flip]
  exact (Draw.cong _ fun y => uniform_equiv (Equiv.addRight (s i • y)) g).trans (Draw.const ..)

/-- Any two distinct slots are jointly uniform (sec:prices). -/
theorem two {i j : Fin 12} (h : i ≠ j) (g : Coord F → ℝ) :
    (Draw.uniform (Coord F)).E (fun b => g (slot s b i,slot s b j)) =
      (Draw.uniform (Coord F)).E g := by
  exact uniform_equiv (Equiv.ofBijective (fun b => (slot s b i,slot s b j))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨slot_inj s h,rfl⟩)) g

/-- Append an independent key to a uniform origin and direction (sec:prices). -/
def bunch (F : Type) [Field F] [Fintype F] (p : Draw BatchKey) : Draw (Batch F) :=
  ((Draw.uniform (Coord F)).product p).map (fun b => (b.1.1,b.1.2,b.2))

/-- Evaluate the keyed batch law by sampling the affine pair and key separately (sec:prices). -/
lemma bunch_E (p : Draw BatchKey) (f : Batch F → ℝ) :
    (bunch F p).E f = (Draw.uniform (Coord F)).E (fun b => p.E fun k => f (b.1,b.2,k)) := by
  simp only [bunch,Draw.map_E,Draw.product_E]

#print axioms one
#print axioms two
#print axioms bunch
end MIPStar.GapFormal.ScalePrice.Curve
