import Connes.Dinur.BridgeJoin.Charge

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! The shared strategy from subspace inspection, in finite matrices. -/

/-- The same pair of local measurements acts on all three arrays. The
reference is independent of both letters. The intermediate array uses
just the left letter, simultaneously for all right choices. -/
structure Transfer {X Y A B : Type} [Fintype A] [Fintype B] (U V : Type)
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (p : ℝ) (α : X → ℝ) (β : Y → ℝ) (m : X → Y → A → B → ℝ) where
  ξ : U × V → ℂ
  ρ : X → U × V → ℂ
  z : X → Y → U × V → ℂ
  P : X → Projectors A U
  Q : Y → Projectors B V
  ref : sq ξ = p
  mid : ∀ x, sq (ρ x) = p
  last : ∀ x y, sq (z x y) = p
  first : ∀ x, sq (ρ x - ξ) ≤ α x * (1 - p)
  second : ∀ x y, sq (z x y - ρ x) ≤ β y * (1 - p)
  law : ∀ x y a b, pair (z x y) ((P x).E a) ((Q y).E b) = m x y a b

variable {F K L R ι κ : Type} [Fintype F] [Fintype K] [Fintype L] [Fintype R]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {X Y A B I J : Type} [Fintype A] [Fintype B]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (S : Side F K L R X A I ι) (T : Side F K R L Y B J κ)
variable [DecidableEq F] [DecidableEq K] [DecidableEq L] [DecidableEq R]
variable [Nonempty X] [Nonempty Y] (μ : Law F) (v : ι × κ → ℂ)

theorem assemble (hv : sq v = 1) (D : Model S) (E : Model T) :
    Nonempty (Transfer (Fin D.n × Branch F K L R) (Fin E.n × Branch F K L R)
      (pass μ S T v) S.coeff T.coeff (answer μ S T v)) := by
  let D₀ := fun (f : F) (k : K) (_ : L) => D.V f k
  let D₁ := fun (x : X) f k => D.U f k x
  let E₀ := fun (f : F) (k : K) (_ : R) => E.V f k
  let E₁ := fun (y : Y) f k => E.U f k y
  let ξ := bundle μ S.seed T.seed v D₀ E₀
  let ρ := fun x => bundle μ S.seed T.seed v (D₁ x) E₀
  let z := fun x y => bundle μ S.seed T.seed v (D₁ x) (E₁ y)
  let P := fun x => blocks fun c : Branch F K L R =>
    D.P c.1 c.2.1 x c.2.2.1 c.2.2.2
  let Q := fun y => blocks fun c : Branch F K L R =>
    E.P c.1 c.2.1 y c.2.2.2 c.2.2.1
  have h := bundle_sq μ S.seed T.seed S.seed_nn T.seed_nn v (K := K) (U := Fin D.n) (V := Fin E.n)
  refine ⟨⟨ξ,ρ,z,P,Q,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [ξ,h,D₀,E₀,D.gramV,E.gramV,S.mix_fixed,T.mix_fixed,pass]
  · intro x
    simp only [ρ,h,D₁,E₀,D.gramU,E.gramV,S.cond_mean,T.mix_fixed,pass]
  · intro x y
    simp only [z,h,D₁,E₁,D.gramU,E.gramU,S.cond_mean,T.cond_mean,pass]
  · intro x
    dsimp only [ρ,ξ]
    rw [bundle_change_l,h]
    simp only [D₀,D₁,E₀,E.gramV,T.mix_fixed]
    exact shift_l μ S T v hv x _ (fun f k => D.change f k x)
  · intro x y
    dsimp only [z,ρ]
    rw [bundle_change_r,h]
    simp only [D₁,E₁,E₀,D.gramU,S.cond_mean]
    exact shift_r μ S T v hv y _ (fun f k => E.change f k y)
  · intro x y a b
    dsimp only [P,Q,blocks,z]
    rw [bundle_eval _ _ _ S.seed_nn T.seed_nn]
    simp only [D₁,E₁,D.refine,E.refine,answer]

/-- Finite-dimensional bridge with no operator assumptions beyond local
positive submeasurements and refinements. The scalar design and conditional
independence are explicit in the data. -/
theorem transfer [Fintype X] [Fintype Y] [Nonempty A] [Nonempty B] (hv : sq v = 1) :
    ∃ (U V : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Fintype V) (_ : DecidableEq V),
      Nonempty (Transfer U V (pass μ S T v) S.coeff T.coeff (answer μ S T v)) := by
  obtain ⟨D⟩ := model S
  obtain ⟨E⟩ := model T
  exact ⟨_, _, _, _, _, _, assemble S T μ v hv D E⟩

#print axioms assemble
#print axioms transfer
end MIPStar.Connes.Dinur.BridgeJoin
