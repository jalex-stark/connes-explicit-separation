import Connes.Dinur.BridgeJoin.Winning

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! An abstract fixed-play comparison plus a conditional seed domination
bound suffices for the full two-sided conclusion. -/

open scoped Classical
open BridgeFiber

variable {Ω I J L R X Y A B C : Type} [Fintype Ω] [Nonempty Ω]
  [Fintype L] [Fintype R] (T : Trial X Y A B C)
  (t : Targets (Flags Ω I J) L R X Y)
  (dl : I → L → X) (dr : J → R → Y)
  (α : Flags Ω I J → X → I → L → ℝ) (β : Flags Ω I J → Y → J → R → ℝ)

variable [DecidableEq C]
namespace Trial

def flagPass (i : I) (j : J) (o : L → R → A) (p : R → L → B) (ω : Ω) : Prop :=
  (T.lhs t).tag (ω,i,j) i o = (T.rhs t).tag (ω,i,j) j p

def lossAt (x : X) (y : Y) (o : L → R → A) (p : R → L → B) (l : L) (u : R) : ℝ :=
  if T.bad x y (o l u) (p u l) then 1 else 0

omit [Fintype L] [Fintype R] in
theorem loss_range (x : X) (y : Y) (o : L → R → A) (p : R → L → B) (l : L) (u : R) :
    T.lossAt x y o p l u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold lossAt
  split <;> simp

omit [Fintype Ω] [Nonempty Ω] [Fintype L] [Fintype R] in
theorem loss_zero (x : X) (y : Y) (i : I) (j : J) (o : L → R → A) (p : R → L → B)
    {ω : Ω} (h : T.flagPass t i j o p ω) (l : L) (u : R) (ht : t (ω,i,j) l u x y) :
    T.lossAt x y o p l u = 0 := by
  have e := (T.tags _ _ _ _ _ _).mp h l u x y ht
  simp [lossAt,bad,e]

theorem fixed (g₁ g₂ : ℝ) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (a : X → I → L → ℝ) (b : Y → J → R → ℝ) (δ : X → Y → ℝ)
    (sel : ∀ ω i j l u x y, t (ω,i,j) l u x y → dl i l = x ∧ dr j u = y)
    (an : ∀ f x i l, 0 ≤ α f x i l) (bn : ∀ f y j u, 0 ≤ β f y j u)
    (atot : ∀ f x i, ∑ l, α f x i l = 1) (btot : ∀ f y j, ∑ u, β f y j u = 1)
    (hitA : ∀ f x i l, α f x i l ≠ 0 → dl i l = x)
    (hitB : ∀ f y j u, β f y j u ≠ 0 → dr j u = y)
    (ha : ∀ f x i l, α f x i l ≤ a x i l / g₁)
    (hb : ∀ f y j u, β f y j u ≤ b y j u / g₂)
    (miss : ∀ x y i j o p,
      chance (T.lhs t) (T.rhs t) i j o p *
        (∑ l, a x i l * ∑ u, b y j u * T.lossAt x y o p l u) ≤
        δ x y * (1 - chance (T.lhs t) (T.rhs t) i j o p)) :
    Fixed (T.lhs t) (T.rhs t) α β (fun x y => δ x y / (g₁*g₂))
      T.bad T.extra (T.win dl dr) := by
  refine ⟨T.sub_chance t dl dr sel, ?_, T.sub_joint t dl dr α β sel an bn atot btot hitA hitB⟩
  intro x y i j o p
  exact dominated (a := fun ω => α (ω,i,j) x i) (b := fun ω => β (ω,i,j) y j)
    hg₁ hg₂ (fun _ => an _ _ _) (fun _ => bn _ _ _)
    (fun _ => ha _ _ _) (fun _ => hb _ _ _)
    (fun ω => (T.lhs t).tag (ω,i,j) i o = (T.rhs t).tag (ω,i,j) j p)
    (T.lossAt x y o p) (fun l u => (T.loss_range x y o p l u).1) (miss x y i j o p)

end Trial
#print axioms Trial.loss_zero
#print axioms Trial.fixed
end MIPStar.Connes.Dinur.BridgeJoin
