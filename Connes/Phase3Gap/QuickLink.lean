import Connes.Phase3Gap.QuickPaths

/-! Compare an empty gate directly with its frame shift in the
same corner. Only the incoming shift is needed for the comparison. -/
namespace MIPStar.Connes.Phase3Gap.Quick
open Square Win Matrix AltPort
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16384
variable {n m d k a b t : ℕ} {ε η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w : Fin m} {i j l r : I} {f : Bool} {s : Attempt c T ε} {V : U d}

theorem transport {X Y : Rect d k} {u v w : U d} {z : U k}
    (h : AtVec Y ε u v) (g : Step η X Y w z) :
    AtVec X (ε+2*η) (u*w) (v*w) := by
  rw [AtVec,Square.L_mul,Square.L_mul]
  have m := Square.Close.L g u
  have n := Square.Close.L g v
  rw [Square.LR] at m n
  exact ((m.trans (Square.Close.R h z)).trans n.symm).mono (by linarith)

def Clear (s : Attempt c T ε) (x : Fin n) (i j : I) :=
  AtVec s.Z (15*ε) (s.ray x i j false) 1

theorem clear (s : Attempt c T ε) {z : J} (u : c.Edge x (c.Y z) i j false) :
    Clear s x i j := by
  have a : Step (5*ε) s.Z (s.frame.atC j) (s.frame.F j) (s.frame.B j) := by
    simpa only [plus_zero] using Shortcut.shift s.frame j 0
  have q := (transport (compare_magic s z u.flip) a).left (s.frame.F i)
  rw [Attempt.edge,plus_flip j i,← mul_assoc,← mul_assoc,Sharp.F_mul,
    show plus (plus i j) j = i by rw [plus_flip (plus i j) j,plus_flip i j,plus_left],Sharp.F_mul,
    plus_self,Sharp.F_zero] at q
  exact q.mono (by linarith)

theorem right (h : s.Rep ε t y i j V) (u : s.Hit (a*ε) x y i j f)
    (v : s.Hit (b*ε) x w i r f) (blank : Clear s x r j) :
    s.Rep ε (t+a+15+b) w i r V := by
  have k := AtVec.left blank (s.ray x i r f)
  rw [Attempt.ray_chain,Bool.xor_false,mul_one] at k
  have z := ((Step.same h u).trans k).to_step v
  apply z.mono
  push_cast
  linarith

theorem left (h : s.Rep ε t y i j V) (u : s.Hit (a*ε) x y i j f)
    (v : s.Hit (b*ε) x w l j f) (blank : Clear s x l i) :
    s.Rep ε (t+a+15+b) w l j V := by
  have z := (right h.reverse u.flip v.flip blank).reverse
  rwa [inv_inv] at z

theorem both (h : s.Rep ε t y i j V) (u : s.Hit (a*ε) x y i j f)
    (v : s.Hit (b*ε) x w l r f) (one : Clear s x i l) (two : Clear s x r j) :
    s.Rep ε (t+a+30+3*b) w l r V := by
  have g := AtVec.left two (s.ray x i r f)
  have k := AtVec.right one (show Step (b*ε) _ _ _ _ from v)
  rw [Attempt.ray_chain,Bool.xor_false,mul_one] at g
  rw [Attempt.ray_chain,Bool.false_xor,one_mul] at k
  have z := (((Step.same h u).trans g).trans k).to_step v
  apply z.mono
  push_cast
  linarith

#print axioms clear
#print axioms right
#print axioms left
#print axioms both
end
end MIPStar.Connes.Phase3Gap.Quick
