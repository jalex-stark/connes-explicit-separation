import Connes.Phase3Gap.Slim
import Connes.Phase3Gap.Payload
import Connes.Phase3Gap.PointForce
import Connes.Phase3Gap.BranchCodec

/-! Use one outer square with three-or-four-answer payloads on different
slots. The unused representatives need only respect the two equivalences. -/
namespace MIPStar.Connes.Phase3Gap.Slim
open Square Crown Amplify
open Tradeoff.Single (Reply Plan SlotA SlotB)
open Mux (Meter)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {q r l t n m w i z : ℕ} (o : Shape q r l t) (p : Plan q r n m) (c : Weft.Play n m)

open Bundle (Relation Compatible)
def Codec.agree (d : Codec q l) (R : Relation n) (u : SlotA q → Option (Fin n))
    (x : Fin q) (a b : I) : Prop :=
  (d.decode x (d.encode x (a,b))).1 = a ∧
    (match u (x,a) with
    | none => True
    | some i => R i b (d.decode x (d.encode x (a,b))).2)

instance (d : Codec q l) (R : Relation n) [∀ i a b, Decidable (R i a b)]
    (u : SlotA q → Option (Fin n)) (x : Fin q) (a b : I) :
    Decidable (d.agree R u x a b) := by
  unfold Codec.agree
  cases u (x,a) <;> dsimp <;> infer_instance

def Codec.SafeAs (d : Codec q l) (R : Relation n) (u : SlotA q → Option (Fin n)) : Prop :=
  ∀ x a b, d.agree R u x a b

variable {R : Relation n} {S : Relation m}

theorem weak_faithful (ok : Compatible c R S) (f : o.left.SafeAs R p.left) (g : o.right.SafeAs S p.right)
    (x : Fin q) (y : Fin r) (u v : Reply) :
    test o p c x y (o.left.encode x u) (o.right.encode y v) = p.check c x y u v := by
  obtain ⟨i,j⟩ := u
  obtain ⟨a,b⟩ := v
  obtain ⟨u,h⟩ := f x i j
  obtain ⟨v,k⟩ := g y a b
  simp only [test,Plan.check,u,v,Plan.board]
  split
  · rename_i t z e d
    rw [e] at h
    rw [d] at k
    rw [ok t z j _ b _ h k]
  · rfl

theorem weak_perfect (ok : Compatible c R S) [NeZero q] [NeZero r] [NeZero n] [NeZero m] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good c)
    (f : o.left.SafeAs R p.left) (g : o.right.SafeAs S p.right) : (game o p c).coValue = 1 := by
  obtain ⟨_,_,_,_,S,good⟩ := Tradeoff.Single.perfect_strat p c hj hc hg
  change (game o p c).toGame.coValue = 1
  apply Nine.regroup S o.left.encode o.right.encode _ (positive o p c).ne'
  intro x y u v bad
  apply good x y u v
  change (table (fun _ _ => 1) (test o p c)).toGame.V x y
    (o.left.encode x u) (o.right.encode y v) = false at bad
  rwa [table_accept,weak_faithful _ _ _ ok f g] at bad

variable {o p c} [NeZero q] [NeZero r]

variable [NeZero l] [NeZero t]

#print axioms weak_perfect
end MIPStar.Connes.Phase3Gap.Slim
