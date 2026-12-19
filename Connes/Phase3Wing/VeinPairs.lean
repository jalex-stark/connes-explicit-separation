import Connes.Phase3Wing.GraftBuild
import Connes.Phase3Wing.VeinStripe
import Connes.Phase3Wing.VeinStripeTwo

/-! On every linked request one primary projection has an original
measurement. The more expensive mirror is used only for the other bit. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Matrix AltPort Square Trit Clip Cross
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {s : Scheme l w} {X : Fin l → Obs d}
  {i : Fin l} {x y : Pin w}

def Native (T : Rect d k) (A : M k) (δ : ℝ) :=
  ∃ P : M d, IsStarProjection P ∧ Square.Close (3*δ) (P*T) (T*A)

theorem primary (h : Raw T Q X s δ) (e : x.1 = (s i).key.1) :
    Native T (Clip.read Q x) δ := by
  have t := (h i).key
  rcases (show ∀ a b : K, a = b ∨ a = opp b by decide) x.2 (s i).key.2 with b|b
  · rw [Prod.ext e b]
    exact ⟨_,active_proj _,t⟩
  · rw [Clip.read,reply,e,b,pick_other]
    exact ⟨_,(active_proj _).one_sub,Trit.compl t⟩

theorem tagged (h : Raw T Q X s δ) (g : Registers T Q (84000*δ))
    (a : x.1 = (s i).key.1) (b : Clip.tagged (s i) y.1 = true) :
    Near T (Clip.read Q x) (Clip.read Q y) (32000*δ) := by
  obtain ⟨t,c,r⟩ := List.any_eq_true.mp b
  have z : Near T (Clip.read Q (s i).key) (Clip.read Q t) (32000*δ) :=
    (Graft.near ((h i).tests _ c) (Clip.proj Q _) (Clip.proj Q _)
      (g.left_proj t) (g.agree t)).mono (by linarith only [g.nonneg])
  exact ((z.change a).flip.change (beq_iff_eq.mp r).symm).flip

theorem linked_pair (h : Raw T Q X s δ) (g : Registers T Q (84000*δ))
    (p : linked (s i) x.1 y.1 = true) :
    Near T (Clip.read Q x) (Clip.read Q y) (32000*δ) ∧
    (Native T (Clip.read Q x) δ ∨ Native T (Clip.read Q y) δ) := by
  simp only [linked,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at p
  rcases p with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨Vein.tagged h g a b,.inl (primary h a)⟩
  · exact ⟨(Vein.tagged (x:=y) (y:=x) h g a b).flip,.inr (primary h a)⟩

theorem paired (h : Raw T Q X s δ) (g : Registers T Q (84000*δ))
    (p : linked (s i) x.1 y.1 = true) :
    ∃ z, Meet T z (Clip.read Q x) (Clip.read Q y) (14000000*δ) ∧
      Square.Close (40*(84000*δ)) (active z*T) (T*Clip.read Q x) := by
  have n : 0 ≤ δ := by linarith only [g.nonneg]
  obtain ⟨v,r⟩ := linked_pair (x:=x) (y:=y) h g p
  rcases r with ⟨P,e,a⟩ | ⟨P,e,a⟩
  · obtain ⟨z,m,k⟩ := Graft.build (by positivity) e (g.left_proj y) (Clip.proj Q _)
      (Clip.proj Q _) a (g.agree y) v
    exact ⟨z,⟨m.key.mono (by linarith),m.on.trans (by linarith),m.off.trans (by linarith)⟩,
      k.mono (by linarith)⟩
  · obtain ⟨z,m,k⟩ := Graft.build (by positivity) (g.left_proj x) e (Clip.proj Q _)
      (Clip.proj Q _) (g.agree x) a v
    exact ⟨z,⟨m.key.mono (by linarith),m.on.trans (by linarith),m.off.trans (by linarith)⟩,k⟩

#print axioms linked_pair
#print axioms paired
end
end MIPStar.Connes.Phase3Wing.Vein
