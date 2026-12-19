import Connes.Phase3Small.SprigDirect

/-! To hide a selector on one signal branch, swap the two report
bits before the sequential measurement and back afterwards. -/
namespace MIPStar.Connes.Phase3Small.Bloom
open Square Matrix Weft Phase3Weft Finset
open Win (sign)
variable {d k n m l t : ℕ}

def swap : Equiv.Perm I := Equiv.swap 1 2

theorem twice : ∀ b, swap (swap b) = b := by decide
theorem left : ∀ b, sign (swap b) 0 = sign b 1 := by decide
theorem right : ∀ b, sign (swap b) 1 = sign b 0 := by decide

noncomputable section
def flip (Q : Obs k) : Obs k where
  P i := Q.P (swap i)
  ok := ⟨fun i => Q.ok.adj (swap i), fun i => Q.ok.idem (swap i),
    fun i j h => Q.ok.orth (swap i) (swap j) (swap.injective.ne h),Equiv.sum_comp swap Q.P |>.trans Q.ok.total⟩

theorem first (Q : Obs k) (v : Bool) : part (flip Q) 0 v = part Q 1 v := by
  rw [Weft.expand, Weft.expand, Finset.sum_filter, Finset.sum_filter]
  conv_rhs => rw [← Equiv.sum_comp swap]
  simp only [flip,right]

theorem second (Q : Obs k) (v : Bool) : part (flip Q) 1 v = part Q 0 v := by
  rw [Weft.expand, Weft.expand, Finset.sum_filter, Finset.sum_filter]
  conv_rhs => rw [← Equiv.sum_comp swap]
  simp only [flip,left]

def read (Q R : Obs k) (ℓ : Bool) (b : I) :=
  Sprig.read (flip Q) (flip R) ℓ (swap b)

theorem full (Q R : Obs k) (ℓ : Bool) :
    ∑ b, (read Q R ℓ b)ᵀᴴ * (read Q R ℓ b)ᵀ = 1 := by
  let f := Sprig.read (flip Q) (flip R) ℓ
  exact (Equiv.sum_comp swap (fun b => (f b)ᵀᴴ * (f b)ᵀ)).trans (Sprig.full _ _ _)

variable {s : Layout n l t} {T : Rect d k}

theorem unchanged (ℓ : Bool) (V : I → I → Bool)
    (z : ∀ a b v, sign b 1 = sign v 1 → V a b = V a v)
    (P : Fin l → Obs d) (x : Fin l ⊕ Fin t) (Q R : Obs k) :
    (∑ a, ∑ b, if V a b then 0 else entry s P x a T (read Q R ℓ b)) =
    (∑ a, ∑ b, if V a b then 0 else entry s P x a T (Q.P b)) := by
  have h := Sprig.unchanged (s:=s) (T:=T) ℓ (fun a b => V a (swap b))
    (.inr fun a b v e => z a _ _ (by simp only [right,e])) P x (flip Q) (flip R)
  refine Eq.trans ?_ (h.trans ?_)
  all_goals
    refine sum_congr rfl fun a _ => ?_
    first
    | conv_lhs => rw [← Equiv.sum_comp swap]
  · simp only [read,twice]
  · simp only [flip,twice]

#print axioms first
#print axioms unchanged
#print axioms full
end
end MIPStar.Connes.Phase3Small.Bloom
