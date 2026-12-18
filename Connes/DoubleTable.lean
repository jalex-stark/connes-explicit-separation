module

public import Connes.DoubleEncode
public import Connes.NineGate
public import Connes.NineBob
public import Connes.MuxRules
public import Connes.Amplify.Table
public import Connes.Amplify.Labels

@[expose] public section
/-! DOUBLE §5. The executable finite table and local regrouping rule. -/
namespace MIPStar.Connes.Double
open Square Amplify

variable {n m : ℕ} (w : Roles) (p : Plan n m) (c : Weft.Play n m) (l r : ℕ)

def predicate (x y : J) (a : Fin l) (b : Fin r) : Bool :=
  check w (p.board c) x y (recv p.left l x a) (recv p.right r y b)

def game : CGame := table (fun _ _ => 1) (predicate w p c l r)

theorem count : (game w p c l r).weights.length = 9 := table_size _ _

theorem weight (x y : J) : (game w p c l r).toGame.w x y = 1 := by
  change ((table (fun _ _ => 1) (predicate w p c l r)).weight x y : ℝ) = _
  rw [table_weight,Nat.cast_one]

theorem amount :
    (game w p c l r).toGame.total = (played w (p.board c) (recv p.left l) (recv p.right r)).total := by
  rw [total]
  change (∑ x : J, ∑ y : J, (game w p c l r).toGame.w x y) = _
  simp only [weight]
  norm_num [J]

noncomputable def labels :
    Labels (played w (p.board c) (recv p.left l) (recv p.right r)) (game w p c l r).toGame where
  x := Equiv.refl _
  y := Equiv.refl _
  a := Equiv.refl _
  b := Equiv.refl _
  law x y := congrArg₂ (· / ·) (weight w p c l r x y) (amount w p c l r)
  accept x y u v := by
    change (table (fun _ _ => 1) (predicate w p c l r)).toGame.V x y u v = _
    rw [table_accept]
    rfl

variable {l r p}

theorem keep (u v : Slot) (a b : I) :
    p.board c u v (digit p.left u a) (digit p.right v b) = p.board c u v a b := by
  cases e : p.left u <;> cases f : p.right v <;> simp [Plan.board,digit,e,f]

theorem unchanged (h : fits p.left l) (k : fits p.right r) (x j : J) (u v : Reply) :
    (played w (p.board c) (recv p.left l) (recv p.right r)).V x j
      (send p.left h x u) (send p.right k j v) = check w (p.board c) x j u v := by
  rcases u with ⟨a,i,s⟩
  rcases v with ⟨b,t,z⟩
  simp only [played,visible,check,test,keep]

#print axioms labels
#print axioms unchanged
end MIPStar.Connes.Double
