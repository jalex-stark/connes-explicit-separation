import Connes.Dinur.BridgeJoin.Fixed
import Connes.Dinur.BridgeFiber.Selected
import Connes.Dinur.BridgeFourier.Raw

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! A finite field and an arbitrary prefix code, allowing non-uniform
depths. A code includes the decoder's correctness on prefix hits. -/
open BridgeFiber

structure Code (X K V Y W : Type) (Z : X → Type)
    [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    [AddCommGroup W] [Module K W] [∀ x, AddCommGroup (Z x)] [∀ x, Module K (Z x)]
    [Fintype V] [Fintype W] [DecidableEq Y] [Fintype Y] [∀ x, Fintype (Z x)] where
  C : ∀ x, W →ₗ[K] Z x
  onto : ∀ x, Function.Surjective (C x)
  b : ∀ x, Z x
  dec : W → X
  hit : ∀ x w, C x w = b x → dec w = x
  n : ℕ
  large : 1 < n
  enough : Fintype.card W ≤ n
  lower : ∀ (H : V →ₗ[K] Y) (i : V), n ≤ (fiber H i).card
  fits : ∀ x, Fintype.card (Z x) ≤ Fintype.card Y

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

namespace Code

def decode (i : V) (l : L₀) := P.dec (l.1 i + l.2)

def plan {F : Type} (h : F → V →ₗ[K] Y) (j : F → V) : Plan F X K V Y W Z :=
  ⟨h,j,P.C,P.onto,P.b,P.n,P.large,P.enough,fun f => P.lower (h f) (j f)⟩

def coeff (x : X) := ((Fintype.card (Z x) : ℝ) - 1) / (P.n - 1 : ℝ)

def g := 1 - ((Fintype.card W : ℝ) - 1) / P.n

def charge (x : X) (y : X') :=
  max (BridgeFourier.rate Y (Z x)) (BridgeFourier.rate Y' (Z' y)) / (P.g * Q.g)

def select (H : V →ₗ[K] Y) (i : V) (x : X) (s : L₀) :=
  P.C x (s.1 i + s.2) = P.b x ∧
    ∃ M : Y →ₗ[K] Z x, Function.Surjective M ∧ (P.C x).comp s.1 = M.comp H

def targets : Targets F₀ L₀ R₀ X X' :=
  fun f l u x y => P.select f.1.1 f.2.1 x l ∧ Q.select f.1.2 f.2.2 y u

theorem target_hit (ω : Ω₀) (i : V) (j : V') (l : L₀) (u : R₀) (x : X) (y : X')
    (h : P.targets Q (ω,i,j) l u x y) :
    P.decode i l = x ∧ Q.decode j u = y :=
  ⟨P.hit _ _ h.1.1,Q.hit _ _ h.2.1⟩

end Code

set_option maxHeartbeats 2500000 in
theorem raw_loss [CharP K 2] [CharP K' 2] [Fintype K] [Fintype K']
    [Fintype (V →ₗ[K] Y)] [Fintype (V' →ₗ[K'] Y')] [Fintype (V →ₗ[K] W)] [Fintype (V' →ₗ[K'] W')]
    [∀ x, DecidableEq (Z x)] [∀ x, DecidableEq (Z' x)] [DecidableEq C]
    (x : X) (y : X') (i : V) (j : V') (o : L₀ → R₀ → A) (p : R₀ → L₀ → B) :
    chance (T.lhs (P.targets Q)) (T.rhs (P.targets Q)) i j o p *
        (∑ l, (P.plan (F := F₀) (fun f => f.1.1) (fun f => f.2.1)).raw x i l *
          ∑ u, (Q.plan (F := F₀) (fun f => f.1.2) (fun f => f.2.2)).raw y j u * T.lossAt x y o p l u)
      ≤ max (BridgeFourier.rate Y (Z x)) (BridgeFourier.rate Y' (Z' y)) *
        (1 - chance (T.lhs (P.targets Q)) (T.rhs (P.targets Q)) i j o p) := by
  let a := P.plan (F := F₀) (fun f => f.1.1) (fun f => f.2.1)
  let b := Q.plan (F := F₀) (fun f => f.1.2) (fun f => f.2.2)
  unfold chance
  rw [split_product]
  refine BridgeFourier.raw_missed_fair a b x y i j (P.fits x) (Q.fits y)
    (T.lossAt x y o p) (T.loss_range x y o p)
    (fun H G => (T.lhs (P.targets Q)).tag ((H,G),i,j) i o =
      (T.rhs (P.targets Q)).tag ((H,G),i,j) j p) ?_
  intro H G h l u h₁ h₂ M N hm hn f g
  exact T.loss_zero (P.targets Q) x y i j o p (ω := (H,G)) h l u
    ⟨⟨h₁,M,hm,f⟩,⟨h₂,N,hn,g⟩⟩

#print axioms Code.target_hit
#print axioms raw_loss
end MIPStar.Connes.Dinur.BridgeJoin
