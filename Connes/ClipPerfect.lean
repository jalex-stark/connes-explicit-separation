module

public import Connes.ClipOrigin

@[expose] public section
/-! CLIP §4. Perfect score in the signed representation. -/
namespace MIPStar.Connes.Clip

open Square Trit Wire
open Win hiding K size
noncomputable section

variable {n m w l : ℕ} {c : Board n m} {p : Plan n w}
  {s : Scheme l w} {o : Fin l → Origin n m w}
  {G : Type} [Group G] {z : Fin m → K → G} {v : Fin n → I → G} {j : G}

def pull (o : Fin l → Origin n m w) (S : CoStrategy (A n m) (Fin w) I I (H G)) :
    CoStrategy (Fin l) (Fin w) I I (H G) where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x := S.alice ((o x).left,0)
  bob := S.bob
  alice_pos _ := S.alice_pos _
  bob_pos := S.bob_pos
  alice_sum _ := S.alice_sum _
  bob_sum := S.bob_sum
  comm _ := S.comm _

attribute [local irreducible] effect in
theorem perfect [NeZero l] (e : honest c p s o = true) (g : valid c p = true)
    (hl : j ≠ 1) (h2 : j*j = 1) (hc : ∀ r : G, j*r = r*j)
    (u : ∀ y i, c.col y = some i → ∀ q, z y q = 1) (h : c.Fits j z v) :
    (Clip.game s).coValue = 1 := by
  apply Rule.perfect (Equiv.refl _) (Equiv.refl _) (Clip.rules s)
    (pull o (exactPlay c p z v j hl)) (fun i => (o i).pack)
    (fun y => send c (p.rep y)) (Clip.positive s)
  intro r a i b f
  obtain ⟨x,t,q,hx,l⟩ := occurrence e a
  obtain ⟨d,k⟩ := Wire.identify u h g x t hx b
  rw [q] at d k
  rw [d] at f
  cases t₀ : (o r.x).left with
  | inl x' =>
    obtain ⟨rfl,v₀⟩ := by_gate t₀ l f
    simp only [pull,exactPlay,t₀,potential,Trit.scale,view,k]
    exact zero_row h2 hc _ _ _ _ v₀
  | inr y =>
    obtain ⟨rfl,v₀⟩ := by_box t₀ l f
    simp only [pull,exactPlay,t₀,potential,Trit.scale,view,k]
    exact shadow h2 hc u h _ _ _ _ v₀

#print axioms perfect

end
end MIPStar.Connes.Clip
