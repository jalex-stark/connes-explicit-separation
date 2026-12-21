import Deprecated.Connes.EchoTwin
import Deprecated.Connes.Phase3Wing.HarpRead
import Deprecated.Connes.Phase3Wing.NacreCheckBase

/-! Use the adjusted potentials, applying the signed readout only
at the matching where its two sides have different signs. -/
namespace MIPStar.Connes.Phase3Wing.Silica
open Nacre
open Square Trit Wire
open Harp (table plan exceptional regular fits)
open Win hiding K size
noncomputable section

private theorem trace {r : Clip.Check 97 60} (a : r ∈ Clip.rules scheme) :
    ∃ x t, plan.addr x t = r.y ∧ live table x t = true ∧
      Clip.consistent table (witness r.x) x t r.accept = true ∧
      ((x,t) = (18,1) → (witness r.x).left = .inl 18) := by
  have h := List.all_eq_true.mp honest r a
  have f := List.all_eq_true.mp safe r a
  simp only [Clip.certifies,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨_,_,h.1.1,h.1.2,h.2,?_⟩
  intro e
  simp only [Prod.mk.eta] at e
  have t : ((witness r.x).left == .inl 18) = true := by simpa [e] using f
  generalize (witness r.x).left = k at t ⊢
  cases k with
  | inl x =>
    change (x == 18) = true at t
    exact congrArg Sum.inl (beq_iff_eq.mp t)
  | inr _ => contradiction

variable {G : Type} [Group G] {l : G} {z : Fin 32 → K → G} {v : Fin 53 → I → G}

attribute [local irreducible] effect in
theorem sync (hl : l ≠ 1) (h2 : l*l = 1) (hc : ∀ g : G, l*g = g*l)
    (u : ∀ y i, table.col y = some i → ∀ q, z y q = 1) (h : table.Fits l z v) :
    SyncScore.Model game.toGame (BinaryScore.bits rfl) := by
  refine Echo.latent (Echo.sheet (Clip.rules scheme)).played (BinaryScore.bits rfl)
    (Echo.twin table plan witness z v hl) (.inl 0) Sum.inl Sum.inr
    (fun i => (witness i).pack) (fun y => send table (plan.rep y))
    (Echo.twin_agrees table plan witness z v hl hc) ?_
  intro a y i b pos bad
  obtain ⟨r,a,rfl,rfl,f⟩ := Echo.failure (Clip.rules scheme) a y _ _ pos bad
  change r.accept ((witness r.x).pack i) (send table (plan.rep r.y) b) = false at f
  change effect .L (potential table z v ((witness r.x).left,0)) (Trit.scale table ((witness r.x).left,0))
    (view table ((witness r.x).left,0) i) (right table v (plan.rep r.y) b (state l)) = 0
  obtain ⟨x,t,q,hx,g,gl⟩ := trace a
  by_cases e : (x,t) = (18,1)
  · specialize gl e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    have d : plan.rep r.y = (2,1) := by rw [← q]; rfl
    rw [d] at f
    obtain ⟨_,ei⟩ := Clip.by_gate gl g f
    simp only [gl,potential,Trit.scale,view,d]
    exact exceptional h2 hc u h i b ei
  obtain ⟨d,k⟩ := regular u h x t hx e b
  rw [q] at d k
  rw [d] at f
  cases t₀ : (witness r.x).left with
  | inl x' =>
    obtain ⟨rfl,v₀⟩ := Clip.by_gate t₀ g f
    simp only [potential,Trit.scale,view,k]
    exact zero_row h2 hc _ _ _ _ v₀
  | inr y =>
    obtain ⟨rfl,v₀⟩ := Clip.by_box t₀ g f
    simp only [potential,Trit.scale,view,k]
    exact shadow h2 hc u h _ _ _ _ v₀

theorem model : SyncScore.Model game.toGame (BinaryScore.bits rfl) := by
  obtain ⟨G,_,⟨t⟩⟩ := Twine.solution
  exact sync t.base.nontrivial t.base.involution t.base.central
    (Twine.Frame.magic t) (fits t.base.involution t.base.central (Twine.Frame.fits t))

end
end MIPStar.Connes.Phase3Wing.Silica
