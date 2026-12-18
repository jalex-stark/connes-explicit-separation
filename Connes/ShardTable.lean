module

public import Connes.ShardEncode
public import Connes.DoubleTable

@[expose] public section
/-! SHARD §3. The table of the uniform game. -/
namespace MIPStar.Connes.Shard
open Square Amplify
open Double (Roles check played total)
variable {n m : ℕ} (w : Roles) (s : Sheet n m) (c : Weft.Play n m) (l r : ℕ)

def predicate (x y : J) (a : Fin l) (b : Fin r) : Bool :=
  check w (s.board c) x y (s.recv l x a) (Double.recv s.p.right r y b)

def game : CGame := table (fun _ _ => 1) (predicate w s c l r)
theorem count : (game w s c l r).weights.length = 9 := table_size _ _

theorem weight (x y : J) : (game w s c l r).toGame.w x y = 1 := by
  change ((table (fun _ _ => 1) (predicate w s c l r)).weight x y : ℝ) = _
  rw [table_weight,Nat.cast_one]

theorem amount :
    (game w s c l r).toGame.total = (played w (s.board c) (s.recv l) (Double.recv s.p.right r)).total := by
  rw [total]
  change (∑ x : J, ∑ y : J, (game w s c l r).toGame.w x y) = _
  simp only [weight]
  norm_num [J]

noncomputable def labels :
    Labels (played w (s.board c) (s.recv l) (Double.recv s.p.right r))
      (game w s c l r).toGame where
  x := Equiv.refl _
  y := Equiv.refl _
  a := Equiv.refl _
  b := Equiv.refl _
  law x y := congrArg₂ (· / ·) (weight w s c l r x y) (amount w s c l r)
  accept x y u v := by
    change (table (fun _ _ => 1) (predicate w s c l r)).toGame.V x y u v = _
    rw [table_accept]
    rfl

theorem retains (u v : Double.Slot) (a b : I) (e : s.p.board c u v a b = true) :
    s.board c u v (s.showAt u a) (Double.digit s.p.right v b) = true := by
  rw [Sheet.board,decide_eq_true_eq]
  cases i : s.p.left u with
  | none => exact ⟨_,rfl,by simp [Double.Plan.board,i]⟩
  | some x =>
    refine ⟨a,?_,?_⟩
    · simp [Sheet.read,Sheet.showAt,Sheet.digit,i,Sheet.keep]
    cases j : s.p.right v
    · simp [Double.Plan.board,j]
    · simpa [Double.digit,j] using e

variable {l r s}

theorem preserves (h : s.fits l) (k : Double.fits s.p.right r) (x j : J) (u v : Double.Reply)
    (e : (played w (s.board c) (s.recv l) (Double.recv s.p.right r)).V x j
      (s.send h x u) (Double.send s.p.right k j v) = false) :
    check w (s.p.board c) x j u v = false := by
  rcases u with ⟨a,i,y⟩
  rcases v with ⟨b,t,z⟩
  apply Bool.eq_false_iff.mpr
  intro q
  simp only [check,Double.test,Bool.and_eq_true] at q
  simp only [played,Sheet.visible,Double.visible,check,Double.test,q.1,q.2.1,
    retains s c _ _ _ _ q.2.2,Bool.and_self] at e
  exact Bool.false_ne_true e.symm

#print axioms labels
#print axioms preserves
end MIPStar.Connes.Shard
