import Connes.Phase3Wing.HeddleSlim

/-! Full 16-answer single-square games use the same estimate. Identity
codecs recover the standard product labels. Zero moved rows is allowed. -/
namespace MIPStar.Connes.Phase3Wing.Heddle.Single
open Square Crown Phase3Gap
open Tradeoff.Single (Plan SlotA Result)
open Phase3Gap.Slim (Shape Codec)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {q r l t n m i b : ℕ} {p : Plan q r l (m+t)} {s : Weft.Layout n l t}
  {c : Board n m} {C : ℝ}

def codec (q : ℕ) : Codec q 16 where
  encode _ a := finProdFinEquiv a
  decode _ a := (finProdFinEquiv : I × I ≃ Fin 16).symm a

theorem safe (u : SlotA q → Option (Fin n)) : (codec q).Safe u := by
  intro x a b
  simp [codec]

theorem close [NeZero q] [NeZero r] [NeZero l] [NeZero (m+t)] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good (s.board c))
    (v : p.Valid (s.board c)) (g : s.Valid c) (w : Heddle.Single p s c)
    (read : Point.Reading c C) (pc : 8 ≤ C)
    (hb : (q:ℝ)*r*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Result (p.cgame (s.board c)) q r (2*i+b) := by
  let o : Shape q r 16 16 := ⟨codec _,codec _⟩
  have u := Heddle.Slim.point_close (o:=o) hj hc hg v (safe p.left) (safe p.right) g w read pc hb h
  have z : Phase3Gap.Slim.game o p (s.board c) = p.cgame (s.board c) := rfl
  rw [z] at u
  exact ⟨u.valid,u.nX,u.nY,u.nA,u.nB,u.weights,u.co,u.finite,u.strict⟩

#print axioms close
end MIPStar.Connes.Phase3Wing.Heddle.Single
