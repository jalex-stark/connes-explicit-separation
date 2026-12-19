import Connes.Phase3Wing.HeddleSingle
import Connes.Phase3Gap.PilotTransport

namespace MIPStar.Connes.Phase3Wing.Heddle.Slim
open Square Crown Phase3Gap Amplify Phase3Gap.Slim
open Tradeoff.Single (Plan)
open Mux (Meter)
set_option maxHeartbeats 2100000
set_option maxRecDepth 16384

variable {q r A B l t n m i b : ℕ} {o : Shape q r A B}
  {p : Plan q r l (m+t)} {s : Weft.Layout n l t} {c : Board n m} {C : ℝ}
  [NeZero q] [NeZero r] [NeZero A] [NeZero B]

theorem fixed_bound (v : p.Valid (s.board c)) (g : s.Valid c) (w : Single p s c)
    (read : Phase3Wing.Ray.Excludes c C i) (pc : 8 ≤ C)
    (hb : (q:ℝ)*r*(1035*C)^2 ≤ (2:ℝ)^b) :
    (game o p (s.board c)).qValue ≤ 1 - tiny (2*i+b) := by
  let y := s.board c
  change (game o p y).toGame.qValue ≤ _
  apply (game o p y).toGame.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! bad
  obtain ⟨d,k,_,_,T,P,R,ht,hp,hr,hc⟩ :=
    Mux.asymmetric (A:=Fin q) (B:=Fin r) (α:=Fin A) (β:=Fin B) S
  let P' : Fin q → Meter (Fin A) d := fun x => ⟨P x,hp x⟩
  let R' : Fin r → Meter (Fin B) k := fun y => ⟨R y,hr y⟩
  obtain ⟨U,L,W,hu,he,ec⟩ := Heddle.capture (grid p y v) (p.board y) o.left.decode
    o.right.decode (G:=(game o p y).toGame) (spec _ _ _) S.corr_isProb (positive _ _ _)
    (r:=i) (a:=1035) (C:=C) (b:=b) (by rw [total]; exact hb) (by linarith only [pc])
    (uniform _ _ _) (sub_le_comm.mp bad.le) P' R' hc ht
  have all : ∀ x j, j ∈ y.choices x → covers p full x j :=
    fun _ _ _ => ⟨trivial,Or.inr ⟨trivial,trivial,trivial,trivial⟩⟩
  have hC : 0 < 1035*C := by linarith only [pc]
  obtain ⟨_,_,_,hz,⟨z⟩⟩ := forward g w he ec all (by linarith only [Heddle.pos i hC]) hu
  apply read z hz
  rw [show 10*(207/2*amp i 1035 C) = 1035*amp i 1035 C by ring]
  exact (scale i hC).le

theorem fixed_close [NeZero l] [NeZero (m+t)] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good (s.board c))
    (v : p.Valid (s.board c)) (left : o.left.Safe p.left) (right : o.right.Safe p.right)
    (g : s.Valid c) (w : Single p s c) (read : Phase3Wing.Ray.Excludes c C i) (pc : 8 ≤ C)
    (hb : (q:ℝ)*r*(1035*C)^2 ≤ (2:ℝ)^b) :
    Phase3Gap.Bundle.Result (game o p (s.board c)) q r A B (2*i+b) := by
  have hco := perfect o p _ hj hc hg left right
  have hq := fixed_bound (o:=o) v g w read pc hb
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

#print axioms fixed_close
end MIPStar.Connes.Phase3Wing.Heddle.Slim

namespace MIPStar.Connes.Phase3Wing.Heddle.Single
open Square Crown Phase3Gap
open Tradeoff.Single (Plan SlotA Result)
open Phase3Gap.Slim (Shape Codec)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {q r l t n m i b : ℕ} {p : Plan q r l (m+t)} {s : Weft.Layout n l t}
  {c : Board n m} {C : ℝ}

theorem fixed_close [NeZero q] [NeZero r] [NeZero l] [NeZero (m+t)] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good (s.board c))
    (v : p.Valid (s.board c)) (g : s.Valid c) (w : Heddle.Single p s c)
    (read : Phase3Wing.Ray.Excludes c C i) (pc : 8 ≤ C)
    (hb : (q:ℝ)*r*(1035*C)^2 ≤ (2:ℝ)^b) :
    Result (p.cgame (s.board c)) q r (2*i+b) := by
  let o : Shape q r 16 16 := ⟨codec _,codec _⟩
  have u := Heddle.Slim.fixed_close (o:=o) hj hc hg v (safe p.left) (safe p.right) g w read pc hb
  have z : Phase3Gap.Slim.game o p (s.board c) = p.cgame (s.board c) := rfl
  rw [z] at u
  exact ⟨u.valid,u.nX,u.nY,u.nA,u.nB,u.weights,u.co,u.finite,u.strict⟩

#print axioms fixed_close
end MIPStar.Connes.Phase3Wing.Heddle.Single
