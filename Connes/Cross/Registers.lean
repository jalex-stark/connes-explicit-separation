module

public import Connes.Cross.Calc

@[expose] public section
/-! Signed primary and secondary comparisons on the rectangular vector. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Trit Clip
noncomputable section
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {p : Obs d} {s : Scheme l w} {X : Fin l → Obs d}

/-- A single set of projection mirrors for all the binary questions. -/
structure Registers (T : Rect d k) (Q : Clip.Bits w k) (δ : ℝ) where
  nonneg : 0 ≤ δ
  mat : Fin w → M d
  proj : ∀ i, IsStarProjection (mat i)
  copy : ∀ i, Square.Close (40*δ) (mat i*T) (T*yes (Q i))

theorem exists_registers (n : 0 ≤ δ) (h : Raw T Q X s δ) {f : Fin w → Probe l}
    (e : supplied s f = true) : Nonempty (Registers T Q δ) := by
  have z : ∀ i, Copy T (yes (Q i)) δ := fun i => supplies n h e (i,0)
  unfold Copy at z
  choose A g a using z
  exact ⟨n,A,g,a⟩

def flip {w : ℕ} (a : Pin w) : Pin w := (a.1,opp a.2)

namespace Registers

variable (g : Registers T Q δ)

def left (a : Pin w) : M d := pick (g.mat a.1) a.2

theorem left_proj (a : Pin w) : IsStarProjection (g.left a) :=
  pick_mul _ (g.proj _) _

theorem agree (a : Pin w) :
    Square.Close (40*δ) (g.left a*T) (T*read Q a) := by
  rcases a with ⟨i,a⟩
  fin_cases a
  · exact g.copy i
  · exact Trit.compl (g.copy i)

def u (a : Pin w) : U d := sign (g.left_proj a)
def v (Q : Clip.Bits w k) (a : Pin w) : U k := sign (Clip.proj Q a)

theorem involution (a : Pin w) : g.u a * g.u a = 1 :=
  sign_sq _

theorem mirrored (a : Pin w) : Step (80*δ) T T (g.u a) (v Q a) :=
  (dual (g.left_proj a) (Clip.proj Q a) (g.agree a)).mono (by linarith)

theorem flipped (a : Pin w) : g.u (flip a) = -(g.u a) := by
  apply Subtype.ext
  change (sign (g.left_proj (flip a))).val = -(sign (g.left_proj a)).val
  rw [sign_val,sign_val,left,left,flip,pick_other]
  abel

variable {a b c : Pin w}

theorem pair (h : Meet T p (read Q a) (read Q b) δ) :
    AtVec T (2048*δ) (g.u a * g.u b) (g.u b * g.u a) :=
  commute (g.left_proj a) (g.left_proj b) (Clip.proj Q a) (Clip.proj Q b)
    (g.agree a) (g.agree b)
    (near_of_meet h (Clip.proj Q a) (Clip.proj Q b) (g.left_proj b) (g.agree b))
    g.nonneg

def Branch (a b c : Pin w) : Prop :=
  Square.Close (2048*δ) (L (g.u b) (T + L (g.u a) T)) (L (g.u c) (T + L (g.u a) T))

theorem branch (h : Meet T p (read Q a) (read Q b) δ)
    (t : Meet T p (read Q a) (read Q c) δ) : g.Branch a b c := by
  have m := restrictive (g.left_proj a) (g.left_proj b) (Clip.proj Q a) (Clip.proj Q b)
    (g.agree a) (g.agree b) h g.nonneg
  have n := restrictive (g.left_proj a) (g.left_proj c) (Clip.proj Q a) (Clip.proj Q c)
    (g.agree a) (g.agree c) t g.nonneg
  exact (m.trans n.symm).mono (by linarith)

theorem branch_two (h : g.Branch a b c) (t : g.Branch (flip a) b (flip c)) :
    AtVec T (2048*δ) (g.u b * g.u a) (g.u c) := by
  unfold Branch at h t
  rw [flipped,flipped,L_neg,L_neg,← sub_eq_add_neg,sub_L,sub_L] at t
  rw [add_L,add_L] at h
  have v := reverse h t
  rw [show ∀ X Y : Rect d k, (X+Y)-(X-Y) = Y+Y by intros; abel,
    show ∀ X Y : Rect d k, (X+Y) - (-(X-Y)) = X+X by intros; abel] at v
  rw [AtVec,L_mul]
  exact doubled v (by linarith)

end Registers
end
end MIPStar.Connes.Cross
