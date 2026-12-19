import Connes.Phase3Gap.QuickLink

/-! Comparison through an identity slot with reversed sign, followed
by the corresponding link with opposite output sign. -/
namespace MIPStar.Connes.Phase3Wing.Harp
open Phase3Gap Phase3Gap.Quick Square Win Matrix AltPort
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16384
variable {n m d k a b t : ℕ} {ε η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w : Fin m} {i j l r : I} {f : Bool} {s : Attempt c T ε} {V : U d}

theorem negative (s : Attempt c T ε) {z : J} (u : c.Edge x (c.Y z) i j true) :
    AtVec s.Z (15*ε) (s.ray x i j true) 1 := by
  have a : Step (5*ε) s.Z (s.frame.atC j) (s.frame.F j) (s.frame.B j) := by
    simpa only [plus_zero] using Shortcut.shift s.frame j 0
  have q := (transport (compare_magic s z u.flip) a).left (s.frame.F i)
  rw [Attempt.edge,plus_flip j i,← mul_assoc,← mul_assoc,Sharp.F_mul,
    show plus (plus i j) j = i by rw [plus_flip (plus i j) j,plus_flip i j,plus_left],Sharp.F_mul,
    plus_self,Sharp.F_zero] at q
  exact q.mono (by linarith)

theorem signed (h : s.Rep ε t y i j V) (u : s.Hit (a*ε) x y i j false)
    (v : s.Hit (b*ε) x w l r true) (one : AtVec s.Z (15*ε) (s.ray x i l true) 1) (two : Clear s x r j) :
    s.Rep ε (t+a+30+3*b) w l r V := by
  have g := AtVec.left two (s.ray x i r false)
  have k := AtVec.right one (show Step (b*ε) _ _ _ _ from v)
  rw [Attempt.ray_chain,Bool.xor_false,mul_one] at g
  rw [Attempt.ray_chain,one_mul] at k
  have z := (((Step.same h u).trans g).trans k).to_step v
  apply z.mono
  push_cast
  linarith

#print axioms negative
#print axioms signed
end
end MIPStar.Connes.Phase3Wing.Harp
