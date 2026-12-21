import Connes.Phase3Gap.BundleSound

/-! Encode the optional payload of a single magic square. An unused
outcome needs a single label. Codecs can vary with the question. -/
namespace MIPStar.Connes.Phase3Gap.Slim
open Square Crown Amplify
open Tradeoff.Single (Reply Plan SlotA SlotB)
open Mux (Meter)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

structure Codec (q l : ℕ) where
  encode : Fin q → Reply → Fin l
  decode : Fin q → Fin l → Reply

structure Shape (q r l t : ℕ) where
  left : Codec q l
  right : Codec r t

variable {q r l t n m w i z : ℕ} (o : Shape q r l t) (p : Plan q r n m) (c : Weft.Play n m)

def Codec.Safe (d : Codec q l) (u : SlotA q → Option (Fin n)) : Prop :=
  ∀ x a b, (d.decode x (d.encode x (a,b))).1 = a ∧
    (u (x,a) ≠ none → (d.decode x (d.encode x (a,b))).2 = b)

def test : Test (Fin q) (Fin r) (Fin l) (Fin t) :=
  fun x y u v => p.check c x y (o.left.decode x u) (o.right.decode y v)

def game := table (fun _ _ => 1) (test o p c)

theorem uniform (x : Fin q) (y : Fin r) : (game o p c).toGame.w x y = 1 := by
  change ((table (fun _ _ => 1) (test o p c)).weight x y : ℝ) = _
  rw [table_weight,Nat.cast_one]

theorem total : (game o p c).toGame.total = (q:ℝ)*r := by
  change (∑ x : Fin q, ∑ y : Fin r, (game o p c).toGame.w x y) = _
  simp only [uniform]
  simp

theorem positive [NeZero q] [NeZero r] : 0 < (game o p c).toGame.total := by
  rw [total]
  exact mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_pos.mpr (NeZero.pos r))

theorem spec (x : Fin q) (y : Fin r) (a : Fin l) (b : Fin t) :
    (game o p c).toGame.V x y a b =
      p.check c x y (o.left.decode x a) (o.right.decode y b) :=
  table_accept _ _ _ _ _ _

theorem faithful (f : o.left.Safe p.left) (g : o.right.Safe p.right)
    (x : Fin q) (y : Fin r) (u v : Reply) :
    test o p c x y (o.left.encode x u) (o.right.encode y v) = p.check c x y u v := by
  obtain ⟨i,j⟩ := u
  obtain ⟨a,b⟩ := v
  obtain ⟨u,h⟩ := f x i j
  obtain ⟨v,k⟩ := g y a b
  simp only [test,Plan.check,u,v,Plan.board]
  split
  · rename_i e d
    rw [h (by rw [e]; simp),k (by rw [d]; simp)]
  · rfl

theorem perfect [NeZero q] [NeZero r] [NeZero n] [NeZero m] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good c)
    (f : o.left.Safe p.left) (g : o.right.Safe p.right) : (game o p c).coValue = 1 := by
  obtain ⟨_,_,_,_,S,good⟩ := Tradeoff.Single.perfect_strat p c hj hc hg
  change (game o p c).toGame.coValue = 1
  apply Nine.regroup S o.left.encode o.right.encode _ (positive o p c).ne'
  intro x y u v bad
  apply good x y u v
  change (table (fun _ _ => 1) (test o p c)).toGame.V x y
    (o.left.encode x u) (o.right.encode y v) = false at bad
  rwa [table_accept,faithful _ _ _ f g] at bad

variable {o p c} [NeZero q] [NeZero r]

variable [NeZero l] [NeZero t]

#print axioms faithful
end MIPStar.Connes.Phase3Gap.Slim
