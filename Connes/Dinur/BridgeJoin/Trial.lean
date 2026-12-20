import Connes.Dinur.BridgeJoin.Guarantee

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! A deterministic all-position verifier, and the two local summary
functions. The tests represented in an inspected tuple are observable
from the flag even when its matrices have deficient rank. -/

open scoped Classical
open BridgeFiber

structure Trial (X Y A B C : Type) where
  left : X → Y → A → C
  right : X → Y → B → C
  extra : X → Y → A → B → Bool

abbrev Targets (F L R X Y : Type) := F → L → R → X → Y → Prop
abbrev Tags (L R X Y C : Type) := L → R → X → Y → Option C

variable {Ω I J L R X Y A B C : Type} [DecidableEq C] (T : Trial X Y A B C)
namespace Trial

def bad (x : X) (y : Y) (a : A) (b : B) := decide (T.left x y a ≠ T.right x y b)

def win (dl : I → L → X) (dr : J → R → Y) (i : I) (j : J)
    (o : L → R → A) (p : R → L → B) :=
  decide (∀ l u, T.left (dl i l) (dr j u) (o l u) = T.right (dl i l) (dr j u) (p u l) ∧
    T.extra (dl i l) (dr j u) (o l u) (p u l) = true)

variable (t : Targets (Flags Ω I J) L R X Y)

def lhs : Readout (Flags Ω I J) (Tags L R X Y C) L R X A I (L → R → A) where
  tag f _ o l u x y := if t f l u x y then some (T.left x y (o l u)) else none
  get _ l u _ _ o := o l u

def rhs : Readout (Flags Ω I J) (Tags L R X Y C) R L Y B J (R → L → B) where
  tag f _ p l u x y := if t f l u x y then some (T.right x y (p u l)) else none
  get _ u l _ _ p := p u l

omit [DecidableEq C] in
theorem tags (f : Flags Ω I J) (i : I) (j : J) (o : L → R → A) (p : R → L → B) :
    (T.lhs t).tag f i o = (T.rhs t).tag f j p ↔
    ∀ l u x y, t f l u x y → T.left x y (o l u) = T.right x y (p u l) := by
  constructor
  · intro h l u x y ht
    have he := congrFun (congrFun (congrFun (congrFun h l) u) x) y
    simpa [lhs,rhs,ht] using he
  · intro h
    funext l u x y
    by_cases ht : t f l u x y
    · simp [lhs,rhs,ht,h _ _ _ _ ht]
    · simp [lhs,rhs,ht]

omit [DecidableEq C] in
theorem tags_of_win (dl : I → L → X) (dr : J → R → Y)
    (sel : ∀ ω i j l u x y, t (ω,i,j) l u x y → dl i l = x ∧ dr j u = y)
    {i : I} {j : J} {o : L → R → A} {p : R → L → B} (h : T.win dl dr i j o p = true) (ω : Ω) :
    (T.lhs t).tag (ω,i,j) i o = (T.rhs t).tag (ω,i,j) j p := by
  apply (T.tags _ _ _ _ _ _).mpr
  intro l u x y ht
  obtain ⟨rfl,rfl⟩ := sel _ _ _ _ _ _ _ ht
  exact ((of_decide_eq_true h) l u).1

omit [DecidableEq C] in
/-- Agreement for each fine position detected by the two projections of
a flag. The fresh kernel sees actual answer entries from the lists. -/
theorem stable [Fintype I] [Fintype J] [Fintype L] [Fintype R] [DecidableEq I] [DecidableEq J]
    (H : Scheme (Flags Ω I J) L X I) (G : Scheme (Flags Ω I J) R Y J)
    (α : Flags Ω I J → X → I → L → ℝ) (β : Flags Ω I J → Y → J → R → ℝ)
    (sel : ∀ f i j, H.base f i ≠ 0 → G.base f j ≠ 0 → ∀ l u x y, t f l u x y ↔ t (f.1,i,j) l u x y)
    (seed : ∀ f i j, α f = α (f.1,i,j) ∧ β f = β (f.1,i,j)) :
    Stable H G (T.lhs t) (T.rhs t) α β := by
  constructor
  · intro f i j hi hj o p
    rw [T.tags,T.tags]
    simp only [sel f i j hi hj]
  · intro f i j _ _ x y test o p
    simp only [kernel,lhs,rhs,(seed f i j).1, (seed f i j).2]

end Trial

#print axioms Trial.tags
#print axioms Trial.tags_of_win
#print axioms Trial.stable
end MIPStar.Connes.Dinur.BridgeJoin
