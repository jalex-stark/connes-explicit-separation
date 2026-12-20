import Connes.Dinur.TicketBox

/-! An exact perfect commuting realization of the matching table. -/
namespace MIPStar.Connes.Dinur.Ticket
open Square Win Fold65 Crown
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

variable {G : Type} [Group G] (s : Solution G)

def leftV : X → I → G
  | .inl x => rowPot (table.row x) (points s x)
  | .inr t => boxPot (col t) (both s t)

def leftN : X → ℤ
  | .inl x => Win.size ((table.row x).getD 1)
  | .inr _ => 2

def leftC : X → I → I → ℤ
  | .inl x => alice ((table.row x).getD 1)
  | .inr t => bob none (col t)

theorem complete (x : X) : Complete (leftC x) (leftN x) := by
  cases x with
  | inl _ => exact alice_complete _
  | inr _ => exact bob_complete _ _

def rightV : Y → I → G
  | .inl y => boxPot (table.color y) (labels s y)
  | .inr t => boxPot (col t) (both s t)

def rightC : Y → I → I → ℤ
  | .inl y => bob (table.col y) (table.color y)
  | .inr t => bob none (col t)

theorem right_complete (y : Y) : Complete (rightC y) 2 := by
  cases y <;> exact bob_complete _ _

attribute [local irreducible] effect

def play : CoStrategy (Fin (65+56)) (Fin (45+56)) I I (H G) where
  ψ := state s.j
  norm_ψ := state_norm _ s.nontrivial
  alice x a := effect .L (leftV s (spec.x.symm x)) (leftN (spec.x.symm x))
    (leftC (spec.x.symm x) a)
  bob y b := effect .R (rightV s (spec.y.symm y)) 2 (rightC (spec.y.symm y) b)
  alice_pos _ _ := effect_pos .L _ (complete _).pos _
  bob_pos _ _ := effect_pos .R _ (by decide : (0 : ℤ) < 2) _
  alice_sum _ := effect_sum .L _ (complete _)
  bob_sum _ := effect_sum .R _ (right_complete _)
  comm _ _ _ _ := commute _ _ _ _ _ _

theorem vanish (x : X) (y : Y) (a b : I) (h : check x y a b = false) :
    effect .L (leftV s x) (leftN x) (leftC x a)
      (effect .R (rightV s y) 2 (rightC y b) (state s.j)) = 0 := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have lose : table.check x y a b = false := by
        rw [check] at h
        split at h
        · contradiction
        · exact h
      exact forbidden_zero s.j s.involution s.central _ _ _ _ _
        (fun j h => ⟨table.matchCol y j h,magic s y j h⟩) a b
        ((fits s).forbidden x y a b lose)
    | inr t =>
      rw [check] at h
      split at h
      next e =>
        subst x
        refine forbidden_zero s.j s.involution s.central (table.row (row t))
          (points s (row t)) none (col t) (both s t) (by simp) a b ?_
        refine .gate false (not_magic _ _ (relevant t)) ?_ ?_
        · simp [both]
        · simpa only [boxBit,beq_eq_false_iff_ne,Bool.xor_false] using h
      next => contradiction
  | inr t =>
    cases y with
    | inl y =>
      rw [check] at h
      split at h
      next e => exact release_zero s t y e a b h
      next => contradiction
    | inr u =>
      rw [check] at h
      split at h
      next e =>
        subst u
        refine disagree s.involution s.central (col t) (both s t) (both s t) none a b ?_
        intro _
        exact ⟨false,by simp,by simpa using h⟩
      next => contradiction

theorem co_one : spec.game.coValue = 1 := by
  obtain ⟨G,_,⟨t⟩⟩ := solution
  refine spec.perfect (play t) (by rw [mass]; decide) ?_
  intro x y _ a b h
  have zero := vanish t x y a b h
  simp only [CoStrategy.corr,play,Equiv.symm_apply_apply,zero,inner_zero_right,Complex.zero_re]

#print axioms play
#print axioms vanish
#print axioms co_one
end
end MIPStar.Connes.Dinur.Ticket
