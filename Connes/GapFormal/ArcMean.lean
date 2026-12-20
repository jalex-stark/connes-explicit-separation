import Connes.GapFormal.ArcPath

/-! costfirst.tex. Averaging three costs and reducing a common comparison. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Wire Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable [Fintype A] [Fintype B] [Fintype G] [Fintype L] [Fintype T] [DecidableEq T]
  (u : ι × κ → ℂ) (P : Projectors G ι) (Q : Projectors L κ)
  (M : Projectors A ι) (N : Projectors B κ)
  (s : G → Bool) (t : L → Bool) (f : G → T) (g : L → T) (a : A → T) (b : B → T)

omit [Fintype T] in
/-- Applying the same map to both readings cannot increase disagreement (sec:intermediate). -/
theorem post {J : Type} [DecidableEq J] (l : T → J) :
    err u P Q s t (fun i => l (f i)) (fun j => l (g j)) ≤ err u P Q s t f g := by
  unfold err
  rw [← mass_left,← mass_left]
  refine HS.mass_le _ _ _ ?_
  intro i j
  simp only [Stack.disagree,Bool.and_eq_true,decide_eq_true_eq]
  exact fun h => ⟨h.1,fun e => h.2 (congrArg l e)⟩

omit [Fintype T] in
/-- Without failure outcomes the restricted event is ordinary disagreement (sec:intermediate). -/
lemma plain :
    err u P Q (fun _ => true) (fun _ => true) f g =
      event u P Q (fun i j => decide (f i ≠ g j)) := rfl

variable [Fintype U] (μ : Draw U) {x y z w : U → ℝ}
/-- Average the three-term root comparison using the triangle inequality (sec:intermediate). -/
theorem lift3 (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, √(w i) ≤ √(x i)+√(y i)+√(z i)) :
    √(μ.E w) ≤ √(μ.E x)+√(μ.E y)+√(μ.E z) := by
  have k := μ.lift_add (u:=fun i => (√(x i)+√(y i))^2) (v:=z) (f:=w)
    (fun i => by rw [sqrt_sq (by positivity)]; exact h i) (fun _ => sq_nonneg _) hz
  exact k.trans (add_le_add_left (μ.triangle hx hy fun _ => le_rfl) _)

#print axioms post
#print axioms lift3
end MIPStar.GapFormal.ScalePrice.First.Arc
