import Deprecated.Connes.EchoRules
import Deprecated.Connes.EchoCopies

/-! ECHO §2. A binary copy of each honest ternary label in the
restricted-branch games. -/
namespace MIPStar.Connes.Echo
open Square Trit Wire Clip
open Win hiding K size
noncomputable section

variable {n m w l : ℕ} {c : Board n m} {p : Plan n w}
  {s : Scheme l w} {o : Fin l → Origin n m w}
  {G : Type} [Group G] {z : Fin m → K → G} {v : Fin n → I → G} {j : G}

attribute [local irreducible] effect in
theorem mirrored (e : honest c p s o = true) (g : valid c p = true)
    (hl : j ≠ 1) (h2 : j*j = 1) (hc : ∀ r : G, j*r = r*j)
    (u : ∀ y i, c.col y = some i → ∀ q, z y q = 1) (h : c.Fits j z v)
    (b : Bool ≃ Fin 2) : BinaryScore.Mirror (Clip.game s).toGame b := by
  refine mirror (Clip.rules s) (joined c p o z v hl) (fun i => (o i).pack)
    (fun y => send c (p.rep y)) b ?_ (diagonal c p o z v hl hc)
  intro r a i y f
  obtain ⟨x,t,q,hx,l⟩ := occurrence e a
  obtain ⟨d,k⟩ := Wire.identify u h g x t hx y
  rw [q] at d k
  dsimp only at f
  rw [d] at f
  cases t₀ : (o r.x).left with
  | inl x' =>
    obtain ⟨rfl,v₀⟩ := by_gate t₀ l f
    simp only [joined,Sum.elim_inl,pull,exactPlay,t₀,potential,Trit.scale,view,k]
    exact zero_row h2 hc _ _ _ _ v₀
  | inr y' =>
    obtain ⟨rfl,v₀⟩ := by_box t₀ l f
    simp only [joined,Sum.elim_inl,pull,exactPlay,t₀,potential,Trit.scale,view,k]
    exact shadow h2 hc u h _ _ _ _ v₀

theorem total [NeZero l] (s : Scheme l w) : (Clip.game s).toGame.total ≠ 0 := by
  change (Clip.spec s).played.total ≠ 0
  rw [FiniteSpec.total]
  exact ne_of_gt (Nat.cast_pos.mpr (Clip.positive s))

#print axioms mirrored
#print axioms total
end
end MIPStar.Connes.Echo
