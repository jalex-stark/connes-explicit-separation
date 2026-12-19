import Connes.Phase3Gap.QuickSide
import Connes.Phase3Gap.ShiftFive

/-! Growth along the two directed paths is quadratic in their
separate costs. The first path starts at cost ten. -/
namespace MIPStar.Connes.Phase3Gap.Quick
open Square Win Matrix AltPort
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16384
variable {n m d k a b t : ℕ} {ε η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w z : Fin m} {i j l r : I} {f h p q : Bool} {s : Attempt c T ε}

theorem compare_magic (s : Attempt c T ε) (r : J) (e : c.Edge x (c.Y r) i j f) :
    AtVec (s.frame.atC i) (5*ε) (s.edge x i j f) (s.frame.F (plus i j)) := by
  have u := near s e
  have t := e.ne
  obtain ⟨_,p,k,_⟩ := e
  rw [c.colorY] at k
  exact u.change (magic s r k) t

theorem first (s : Attempt c T ε) (r : J) (i j : I) : s.Cross 10 (c.Y r) i j := by
  intro x f e
  have h := compare_magic s r e
  have u := Shortcut.shift s.frame (plus i j) i
  rw [plus_flip (plus i j) i, plus_left,e.sum,c.colorY,Sharp.B_move,Sharp.v,Obs.col_middle] at u
  rw [e.sum,c.colorY] at h
  apply (h.to_step u).mono
  push_cast
  linarith

def Aim (s : Attempt c T ε) (a : ℕ) (y : Fin m) (i j : I) :=
  s.Direction (a*ε+5*ε) y i j

theorem path (g : s.Path η x i l) (il : i ≠ l)
    (u : c.Edge x y i j f) (v : c.Edge x w l j h) :
    s.Direction (η+5*ε) y i j := by
  obtain ⟨t,k⟩ := g
  apply (near s u).infer_diag (near s v) u.ne v.ne il k (h ^^ f)
  rw [Attempt.edge,Attempt.edge,← mul_twist,← twist_mul,twist_xor,Obs.shift_mul,
    plus_flip (plus l j),plus_chain]
  cases h <;> cases f <;> rfl

theorem via_one (il : i ≠ l) (u : c.Edge x y i j f) (v : c.Edge x w l j h)
    (a₁ : s.Cross a z i l) (e : c.Edge x z i l p) :
    Aim s a y i j := path (Attempt.Exchange.path a₁ e) il u v

theorem via_two {z' : Fin m} (il : i ≠ l) (u : c.Edge x y i j f) (v : c.Edge x w l j h)
    (a₁ : s.Cross a z i r) (e : c.Edge x z i r p)
    (a₂ : s.Cross b z' r l) (e' : c.Edge x z' r l q) :
    Aim s (a+b) y i j := by
  rw [Aim,Nat.cast_add,add_mul]
  exact path ((Attempt.Exchange.path a₁ e).extend (Attempt.Exchange.path a₂ e')) il u v

theorem joint (u : Aim s a y i j) (v : Aim s b y j i)
    (lo : 3 ≤ t) (cost : (2*a+10)^2 + (2*b+10)^2 + 20*t ≤ 4*t^2+25) :
    s.Cross t y i j := by
  intro x f e
  have p := s.pos
  have low : (3:ℝ) ≤ t := by exact_mod_cast lo
  have r : (2*(a:ℝ)+10)^2 + (2*(b:ℝ)+10)^2 + 20*t ≤ 4*(t:ℝ)^2+25 := by exact_mod_cast cost
  have l : 0 ≤ ((t:ℝ)-5/2)*ε := mul_nonneg (by linarith only [low]) p
  apply ((near s e).exchange e.ne (a:=a*ε+5*ε) (b:=b*ε+5*ε) u v l ?_).mono (by linarith)
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg ε)]

def cost (i : I) : ℕ := if i = 0 then 0 else 5

theorem incoming (s : Attempt c T ε) (i : I) :
    Step ((cost i:ℝ)*ε) s.Z (s.frame.atC i) (s.frame.F i) (s.frame.B i) := by
  by_cases h : i = 0
  · subst i
    rw [Sharp.F_zero,show s.frame.B 0 = 1 from rfl,cost,if_pos rfl,Nat.cast_zero,zero_mul]
    exact Step.one _
  · simpa only [cost,if_neg h,Nat.cast_ofNat,plus_zero] using Shortcut.shift s.frame i 0

theorem outgoing (s : Attempt c T ε) (i : I) :
    Step ((cost i:ℝ)*ε) (s.frame.atC i) s.Z (s.frame.F i) (s.frame.B i) := by
  have g := (incoming s i).inv
  rwa [Sharp.F_inv,Attempt.frame_inv] at g

theorem hit (u : s.Cross a y i j) (e : c.Edge x y i j f) (p : a+cost i+cost j ≤ t) :
    s.Hit (t*ε) x y i j f := by
  have z := Attempt.Cross.flip u x f e.flip
  rw [Attempt.edge,plus_flip j i] at z
  apply (((outgoing s i).comp z).comp (incoming s j)).mono
  have w := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p : ((a+cost i+cost j:ℕ):ℝ) ≤ t) s.pos
  rw [Nat.cast_add,Nat.cast_add] at w
  linarith only [w]

#print axioms first
#print axioms joint
#print axioms hit
end
end MIPStar.Connes.Phase3Gap.Quick
