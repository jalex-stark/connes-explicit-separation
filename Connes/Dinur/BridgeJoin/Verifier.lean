import Connes.Dinur.BridgeJoin.Code

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Prove every premise of the transfer from a concrete affine verifier. -/
set_option maxHeartbeats 4000000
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
variable [∀ x, DecidableEq (Z x)] [DecidableEq V] [Fintype (V →ₗ[K] W)] [Fintype (V →ₗ[K] Y)]
  [∀ x, DecidableEq (Z' x)] [DecidableEq V'] [Fintype (V' →ₗ[K'] W')] [Fintype (V' →ₗ[K'] Y')]
local notation "D₀" => P.plan (F := F₀) (fun f => Prod.fst (Prod.fst f)) (fun f => Prod.fst (Prod.snd f))
local notation "D₁" => Q.plan (F := F₀) (fun f => Prod.snd (Prod.fst f)) (fun f => Prod.snd (Prod.snd f))
local notation "lhs₀" => T.lhs (P.targets Q)
local notation "rhs₀" => T.rhs (P.targets Q)


theorem code_prior : Prior (D₀).scheme (D₁).scheme := by
  intro z h
  exact disintegrate_flags (fun H i => uniformOn (fiber H i)) (fun G j => uniformOn (fiber G j))
    (fun H => uniform_base H) (fun G => uniform_base G) z h

omit [Fintype (V →ₗ[K] Y)] [Fintype (V' →ₗ[K'] Y')] in
theorem code_stable :
    Stable (D₀).scheme (D₁).scheme lhs₀ rhs₀ (D₀).conditional (D₁).conditional := by
  apply T.stable
  · intro f i j hi hj l u x y
    exact and_congr ((D₀).selected_base f i hi x l).symm ((D₁).selected_base f j hj y u).symm
  · exact fun _ _ _ => ⟨rfl,rfl⟩

variable [CharP K 2] [CharP K' 2] [Fintype K] [Fintype K'] [DecidableEq C]

omit [DecidableEq V] [DecidableEq V'] in
theorem code_fixed :
    Fixed lhs₀ rhs₀ (D₀).conditional (D₁).conditional (P.charge Q)
      T.bad T.extra (T.win P.decode Q.decode) := by
  exact T.fixed (P.targets Q) P.decode Q.decode (D₀).conditional (D₁).conditional
    P.g Q.g (D₀).g_pos (D₁).g_pos (D₀).raw (D₁).raw
    (fun x y => max (BridgeFourier.rate Y (Z x)) (BridgeFourier.rate Y' (Z' y)))
    (P.target_hit Q) (D₀).conditional_nonneg (D₁).conditional_nonneg
    (D₀).conditional_total (D₁).conditional_total
    (fun f x i l h => P.hit _ _ ((D₀).conditional_hit f x i l h))
    (fun f y j u h => Q.hit _ _ ((D₁).conditional_hit f y j u h))
    (D₀).conditional_le (D₁).conditional_le (raw_loss P Q T)

variable [Fintype X] [Fintype X'] [Fintype A] [Fintype B] [Fintype C]
  [Nonempty X] [Nonempty X'] [Nonempty A] [Nonempty B]
  [DecidableEq (Seed K V W)] [DecidableEq (Seed K' V' W')] [DecidableEq A] [DecidableEq B]

theorem verifier {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (D : Local V (L₀ → R₀ → A) ι) (E : Local V' (R₀ → L₀ → B) κ)
    (v : ι × κ → ℂ) (hv : sq v = 1) :
    Guarantee A B P.coeff Q.coeff (P.charge Q) T.bad T.extra
      (score (corr D E v) (T.win P.decode Q.decode)) := by
  refine guarantee (D₀).scheme (D₁).scheme lhs₀ rhs₀ (D₀).conditional (D₁).conditional
    D E v hv (fun f x l i => (D₀).density f x i l) (fun f y u j => (D₁).density f y j u)
    (code_prior P Q) (code_stable P Q T) ?_
  convert code_fixed P Q T using 1

#print axioms code_prior
#print axioms code_stable
#print axioms code_fixed
#print axioms verifier
end MIPStar.Connes.Dinur.BridgeJoin
