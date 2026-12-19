import Connes.Phase3Wing.HarpRead
import Connes.Phase3Wing.PlumCheck

/-! Use the adjusted potentials, applying the signed readout only
at the matching where its two sides have different signs. -/
namespace MIPStar.Connes.Phase3Wing.Plum
open Square Trit Wire
open Harp (table plan exceptional regular fits)
open Win hiding K size
noncomputable section

private theorem trace {r : Clip.Check 98 60} (a : r ∈ Clip.rules scheme) :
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
theorem source (hl : l ≠ 1) (h2 : l*l = 1) (hc : ∀ g : G, l*g = g*l)
    (u : ∀ y i, table.col y = some i → ∀ q, z y q = 1) (h : table.Fits l z v) :
    Nonempty (Pack.Source scheme (Win.H G)) := by
  let M := Clip.pull witness (exactPlay table plan z v l hl)
  let N := Sync.pull (Sync.both table z v l hl) (fun i => (witness i).left) (fun i => (witness i).left)
  let f := fun i => (witness i).pack
  let k := fun y => send table (plan.rep y)
  refine ⟨Pack.group M f k,Pack.group N f f,rfl,rfl,?_,?_⟩
  · intro x i l t
    apply Pack.grouped_zero N f f
    intro a b d r
    apply Sync.copies table z v hl hc
    exact fun a => t (d.symm.trans ((congrArg _ a).trans r))
  intro r a j c err
  apply Pack.grouped_zero M f k
  intro i b wi wb
  have f : r.accept ((witness r.x).pack i) (send table (plan.rep r.y) b) = false :=
    (congrArg₂ r.accept wi wb).trans err
  unfold M
  obtain ⟨x,t,q,hx,g,gl⟩ := trace a
  by_cases e : (x,t) = (18,1)
  · specialize gl e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    have d : plan.rep r.y = (2,1) := by rw [← q]; rfl
    rw [d] at f
    obtain ⟨_,ei⟩ := Clip.by_gate gl g f
    simp only [Clip.pull,exactPlay,gl,potential,Trit.scale,view,d]
    exact exceptional h2 hc u h i b ei
  obtain ⟨d,k⟩ := regular u h x t hx e b
  rw [q] at d k
  rw [d] at f
  cases t₀ : (witness r.x).left with
  | inl x' =>
    obtain ⟨rfl,v₀⟩ := Clip.by_gate t₀ g f
    simp only [Clip.pull,exactPlay,t₀,potential,Trit.scale,view,k]
    exact zero_row h2 hc _ _ _ _ v₀
  | inr y =>
    obtain ⟨rfl,v₀⟩ := Clip.by_box t₀ g f
    simp only [Clip.pull,exactPlay,t₀,potential,Trit.scale,view,k]
    exact shadow h2 hc u h _ _ _ _ v₀

theorem commuting : smaller.coValue = 1 := by
  obtain ⟨G,_,⟨t⟩⟩ := Twine.solution
  obtain ⟨L⟩ := source t.base.nontrivial t.base.involution t.base.central
    (Twine.Frame.magic t) (fits t.base.involution t.base.central (Twine.Frame.fits t))

  exact L.small_perfect paired

#print axioms source
#print axioms commuting
end
end MIPStar.Connes.Phase3Wing.Plum
