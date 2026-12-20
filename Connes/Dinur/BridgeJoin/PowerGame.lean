import Connes.Dinur.BridgeJoin.Game
import Connes.Dinur.BridgeJoin.Verifier

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! The qValue theorem for the finite affine power. An answer is the
entire list at all seed pairs. The verifier uses no extra random bits. -/
set_option maxHeartbeats 6000000

open BridgeFiber
section Generic
variable {I J O P : Type} [Fintype I] [Fintype J]
  [Fintype O] [Fintype P] [Nonempty I] [Nonempty J]

def freeGame (win : I → J → O → P → Bool) : Game I J O P where
  w i j := fair I i * fair J j
  w_nonneg i j := mul_nonneg (fair_nonneg i) (fair_nonneg j)
  V := win

omit [Fintype O] [Fintype P] in
theorem free_total (win : I → J → O → P → Bool) : (freeGame win).total = 1 := by
  simp only [Game.total,freeGame,← Finset.mul_sum,fair_total,mul_one]

theorem free_score (win : I → J → O → P → Bool) (h : I → J → O → P → ℝ) :
    (freeGame win).winProb h = score h win := by
  simp only [Game.winProb, Game.μ, free_total, div_one]
  unfold score expect
  simp only [freeGame,Finset.mul_sum,mul_assoc,mul_ite,mul_one,mul_zero]

def localMeasurement {ι : Type} [Fintype ι] [DecidableEq ι] (M : I → POVM O ι) :
    Local I O ι where
  E i := (M i).E
  pos i o := ((M i).posSemidef o).nonneg
  total i := (M i).sum_eq_one

end Generic

open BridgeFiber
open scoped Classical
variable {X K V Y W : Type} {Z : X → Type}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup W] [Module K W] [∀ x, AddCommGroup (Z x)] [∀ x, Module K (Z x)]
  [Fintype V] [Fintype W] [DecidableEq Y] [Fintype Y] [∀ x, Fintype (Z x)]
  {X' K' V' Y' W' : Type} {Z' : X' → Type}
  [Field K'] [AddCommGroup V'] [Module K' V'] [AddCommGroup Y'] [Module K' Y']
  [AddCommGroup W'] [Module K' W'] [∀ x, AddCommGroup (Z' x)] [∀ x, Module K' (Z' x)]
  [Fintype V'] [Fintype W'] [DecidableEq Y'] [Fintype Y'] [∀ x, Fintype (Z' x)]
  (P : Code X K V Y W Z) (Q : Code X' K' V' Y' W' Z')
  {A B C : Type} (T : Trial X X' A B C)

local notation "Ω₀" => ((V →ₗ[K] Y) × (V' →ₗ[K'] Y'))
local notation "F₀" => Flags Ω₀ V V'
local notation "L₀" => Seed K V W
local notation "R₀" => Seed K' V' W'

def powered : Game V V' (L₀ → R₀ → A) (R₀ → L₀ → B) :=
  freeGame (T.win P.decode Q.decode)

variable [∀ x, DecidableEq (Z x)] [DecidableEq V] [Fintype (V →ₗ[K] W)] [Fintype (V →ₗ[K] Y)]
  [∀ x, DecidableEq (Z' x)] [DecidableEq V'] [Fintype (V' →ₗ[K'] W')] [Fintype (V' →ₗ[K'] Y')]
variable [CharP K 2] [CharP K' 2] [Fintype K] [Fintype K'] [DecidableEq C]
  [Fintype X] [Fintype X'] [Fintype A] [Fintype B] [Fintype C]
  [Nonempty X] [Nonempty X'] [Nonempty A] [Nonempty B]
  [DecidableEq (Seed K V W)] [DecidableEq (Seed K' V' W')] [DecidableEq A] [DecidableEq B]


theorem strategy_guarantee {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QStrategy V V' (L₀ → R₀ → A) (R₀ → L₀ → B) ι κ) :
    Guarantee A B P.coeff Q.coeff (P.charge Q) T.bad T.extra ((powered P Q T).winProb S.corr) := by
  rw [powered,free_score]
  have hv : sq S.ψ = 1 := by rw [sq,S.norm_ψ,Complex.one_re]
  exact verifier P Q T (localMeasurement S.alice) (localMeasurement S.bob) S.ψ hv

/-- §3 soundness. All incidence, rank, conditioning, measurement,
and postselection estimates are derived by the proof. -/
theorem subspace_power (G : Game X X' A B) {δ : ℝ} (hG : G.total ≠ 0)
    (hδ : 0 < δ) (hval : G.qValue ≤ 1 - δ)
    (cmp : ∀ x y a b, G.V x y a b = true ↔ T.left x y a = T.right x y b) :
    (powered P Q T).qValue ≤
      price G P.coeff Q.coeff (P.charge Q) / (δ + price G P.coeff Q.coeff (P.charge Q)) := by
  have h : reject G = T.bad := by
    funext x y a b
    unfold reject Trial.bad
    apply Bool.eq_iff_iff.mpr
    simp [ne_eq, ← cmp]
  refine amplify G _ hG hδ hval ?_
  intro ι κ _ _ _ _ S
  rw [h]
  exact (strategy_guarantee P Q T S).basic

#print axioms free_score
#print axioms strategy_guarantee
#print axioms subspace_power
end MIPStar.Connes.Dinur.BridgeJoin
