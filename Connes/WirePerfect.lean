module

public import Connes.WireShadow
public import Connes.WireGame

@[expose] public section
/-! WIRE §2. A pinning certificate suffices to preserve the perfect
strategy, including all registered occurrences of a shared question. -/
namespace MIPStar.Connes.Wire

open Square Trit
open Win hiding K size
noncomputable section
variable {n m w : ℕ} {c : Board n m} {s : Plan n w}

theorem shade_fail (x : Fin n) (y : Fin m) (p : K) (a : I) (r : K)
    (e : pair_ok c x y p (shade (c.col y) p a) r = false) :
    c.check x y (label (c.color y) r 0) a = false := by
  have t : shade (c.col y) p a ≠ 2 := by
    intro k
    simp [pair_ok,k] at e
  have k := (shade_slot (c.col y) p a _).mp (slot_idx _ t).symm
  simpa only [pair_ok,k,beq_eq_false_iff_ne.mpr t,Bool.false_or] using e

theorem skip_cal (j : J) (a b : I) (t : Option J) (p : K)
    (e : ¬(phase j (side (some j) b) = phase j p ↔ shade t p a ≠ 2)) :
    side t a ≠ side (some j) b := by
  intro h
  apply e
  rw [phase_perm,ne_eq,shade_null,not_not,h]

variable {G : Type} [Group G] {z : Fin m → K → G} {v : Fin n → I → G} {l : G}

attribute [local irreducible] effect in
/-- All comparisons for the same question pair can be intersected. -/
theorem perfect (g : valid c s = true) (hl : l ≠ 1) (h2 : l*l = 1)
    (hc : ∀ g : G, l*g = g*l) (u : ∀ y j, c.col y = some j → ∀ p, z y p = 1)
    (h : c.Fits l z v) : (game c s).coValue = 1 := by
  apply Rule.perfect idxA (Equiv.refl _) (rules c s) (exactPlay c s z v l hl)
    (packA c) (fun q => send c (s.rep q)) (Wire.pos c s)
  intro r e a b f
  simp only [rules,List.mem_append] at e
  rcases e with (e | e) | e
  · obtain ⟨x,_,e⟩ := List.mem_flatMap.mp e
    obtain ⟨p,_,e⟩ := List.mem_flatMap.mp e
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
    obtain ⟨i,k⟩ := identify u h g x j (List.mem_filter.mp hj).2 b
    simp only [rowRule,mainQ,packA,i] at f
    simp only [rowRule,mainQ,exactPlay,potential,Trit.scale,view,k]
    apply zero_row h2 hc
    intro t
    rw [← t,keep] at f
    contradiction
  · obtain ⟨y,_,e⟩ := List.mem_flatMap.mp e
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp e
    obtain ⟨i,k⟩ := identify u h g (c.X 0) (c.color y) (by simp [live,c.rowX]) b
    simp only [calRule,checkQ,packA,i,send_phase,decide_eq_false_iff_not] at f
    simp only [calRule,checkQ,exactPlay,potential,Trit.scale,view,k]
    unfold right
    exact side_zero hc _ _ _ _ _ _ _ (skip_cal _ _ _ _ _ f)
  · obtain ⟨⟨x,y⟩,_,e⟩ := List.mem_flatMap.mp e
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp e
    simp only [boxRule,checkQ,packA] at f
    have z' := shade_fail x y p a _ f
    obtain ⟨i,k⟩ := identify u h g x (c.color y) (check_live c _ _ _ _ z') b
    rw [i] at z'
    simp only [boxRule,checkQ,exactPlay,potential,Trit.scale,view,k]
    exact shadow h2 hc u h _ _ _ _ z'

#print axioms perfect

end
end MIPStar.Connes.Wire
