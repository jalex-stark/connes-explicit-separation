module

public import Connes.Pack.Game
public import Connes.ClipPerfect
public import Connes.Sync.Raw

@[expose] public section
/-! A trit measurement on Alice's side has two compatible tests.
Bob can either check a binary question or copy any trit exactly. -/
namespace MIPStar.Connes.Pack

open Square Sync
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X Y : Type} {a b n m d w : ℕ} {c : Board n m} {p : Wire.Plan n w}
  {s : Layout d w} {o : Fin (d*2) → Clip.Origin n m w}

def group (S : CoStrategy X Y I I H) (f : X → I → Fin a) (g : Y → I → Fin b) :
    CoStrategy X Y (Fin a) (Fin b) H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x := FiniteSpec.collect (f x) (S.alice x)
  bob y := FiniteSpec.collect (g y) (S.bob y)
  alice_pos _ := FiniteSpec.collect_pos _ _ (S.alice_pos _)
  bob_pos _ := FiniteSpec.collect_pos _ _ (S.bob_pos _)
  alice_sum _ := (FiniteSpec.collect_sum _ _).trans (S.alice_sum _)
  bob_sum _ := (FiniteSpec.collect_sum _ _).trans (S.bob_sum _)
  comm _ _ _ _ := by
    simp only [FiniteSpec.collect,Finset.sum_mul,Finset.mul_sum,S.comm]
    exact Finset.sum_comm

theorem grouped_zero (S : CoStrategy X Y I I H) (f : X → I → Fin a) (g : Y → I → Fin b)
    (x : X) (y : Y) (u : Fin a) (v : Fin b)
    (h : ∀ i j, f x i = u → g y j = v → S.alice x i (S.bob y j S.ψ) = 0) :
    (group S f g).alice x u ((group S f g).bob y v S.ψ) = 0 := by
  simp only [group,FiniteSpec.collect,_root_.sum_apply,map_sum]
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
  exact h i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

structure Source (s : Layout d w) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  S : CoStrategy (Fin (d*2)) (Fin w) J K H
  T : CoStrategy (Fin (d*2)) (Fin (d*2)) J J H
  same : T.ψ = S.ψ
  left : T.alice = S.alice
  copies : Copies T
  ok : ∀ r ∈ Clip.rules s, ∀ a b, r.accept a b = false →
    S.alice r.x a (S.bob r.y b S.ψ) = 0

section
open Trit Wire
open Win hiding K size
variable {G : Type} [Group G] {z : Fin m → K → G} {v : Fin n → I → G} {j : G}

attribute [local irreducible] effect in
/-- The honest certificate supplies the same strategy as Clip.perfect
and, in addition, copies of all the grouped trit questions. -/
theorem source (e : Clip.honest c p s o = true) (g : Wire.valid c p = true)
    (hl : j ≠ 1) (h2 : j*j = 1) (hc : ∀ r : G, j*r = r*j)
    (u : ∀ y i, c.col y = some i → ∀ q, z y q = 1) (h : c.Fits j z v) :
    Nonempty (Source s (Win.H G)) := by
  let M := Clip.pull o (exactPlay c p z v j hl)
  let N := Sync.pull (both c z v j hl) (fun i => (o i).left) (fun i => (o i).left)
  let f := fun i => (o i).pack
  let k := fun y => send c (p.rep y)
  refine ⟨group M f k,group N f f,rfl,rfl,?_,?_⟩
  · intro x i l t
    apply grouped_zero N f f
    intro a b d r
    apply copies c z v hl hc
    exact fun a => t (d.symm.trans ((congrArg _ a).trans r))
  · intro r a i b t
    apply grouped_zero M f k
    intro l m w q
    have bad : r.accept ((o r.x).pack l) (send c (p.rep r.y) m) = false := by
      exact (congrArg₂ r.accept w q).trans t
    obtain ⟨x,t,q,hx,e'⟩ := Clip.occurrence e a
    obtain ⟨d,k⟩ := Wire.identify u h g x t hx m
    rw [q] at d k
    rw [d] at bad
    cases t₀ : (o r.x).left with
    | inl x' =>
      obtain ⟨rfl,v₀⟩ := Clip.by_gate t₀ e' bad
      simp only [M,Clip.pull,exactPlay,t₀,potential,Trit.scale,view,k]
      exact zero_row h2 hc _ _ _ _ v₀
    | inr y =>
      obtain ⟨rfl,v₀⟩ := Clip.by_box t₀ e' bad
      simp only [M,Clip.pull,exactPlay,t₀,potential,Trit.scale,view,k]
      exact shadow h2 hc u h _ _ _ _ v₀

#print axioms source

end
end
end MIPStar.Connes.Pack
