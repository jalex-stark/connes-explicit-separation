module

public import Connes.Win.Overlap

@[expose] public section
/-! Perfect commuting strategy from SQUARES.md §2, against every forbidden test.
The tuple of Alice potentials is used only for gates. Bob's identity boxes for
the magic columns use exactly the same measurement as all other boxes. -/
namespace MIPStar.Connes.Win

noncomputable section

variable {G A B : Type} [Group G]

/-- Magic measurements have trivial group labels. -/
def rowPot (r : Option (Fin 3)) (v : Fin 4 → G) : Fin 4 → G :=
  if r = none then v else fun _ => 1

attribute [local irreducible] effect in
/-- Each forbidden event is annihilated already on the state vector. -/
theorem forbidden_zero (j : G) (hj : j*j = 1) (hc : ∀ g : G, j*g = g*j)
    (r : Option (Fin 3)) (v : Fin 4 → G) (c : Option (Fin 3)) (m : Fin 3)
    (z : Fin 2 → G) (hm : ∀ k, c = some k → m = k ∧ ∀ p, z p = 1)
    (a b : Fin 4) (h : Forbidden j r v c m z a b) :
    effect .L (rowPot r v) (size (r.getD 1)) (alice (r.getD 1) a)
      (effect .R (boxPot m z) 2 (bob c m b) (state j)) = 0 := by
  unfold bob
  cases h with
  | magic i k hr hc' bad =>
    obtain ⟨e,hz⟩ := hm k hc'
    rw [hr,hc',e,show rowPot (some i) v = fun _ => (1 : G) from rfl,
      show (some i).getD 1 = i from rfl]
    refine edge_zero hj hc (fun _ => 1) k z (side (some k) b) b (size i) (alice i a)
      false ?_ ?_
    · simp [hz]
    · simpa [pm] using magic_signs i k a b bad
  | miss hr lo hi =>
    rw [hr,show rowPot (some 0) v = fun _ => (1 : G) from rfl,
      show (some (0 : Fin 3)).getD 1 = 0 from rfl]
    exact miss_zero hc m z (side c b) a b lo hi
  | gate f hr he bad =>
    rw [hr,show rowPot none v = v from rfl,show (none : Option (Fin 3)).getD 1 = 1 from rfl]
    exact edge_zero hj hc v m z (side c b) b (size 1) (alice 1 a) f he
      (gate_signs m (side c b) a b f bad)

/-- The amplified signed regular representation as a trusted commuting strategy. -/
def strategy (j : G) (hne : j ≠ 1) (ra : A → Option (Fin 3)) (gate : A → Fin 4 → G)
    (cb : B → Option (Fin 3)) (color : B → Fin 3) (box : B → Fin 2 → G) :
    CoStrategy A B (Fin 4) (Fin 4) (H G) where
  ψ := state j
  norm_ψ := state_norm j hne
  alice x a := effect .L (rowPot (ra x) (gate x)) (size ((ra x).getD 1))
    (alice ((ra x).getD 1) a)
  bob y b := effect .R (boxPot (color y) (box y)) 2 (bob (cb y) (color y) b)
  alice_pos _ _ := effect_pos .L _ (alice_complete _).pos _
  bob_pos _ _ := effect_pos .R _ (by decide : (0 : ℤ) < 2) _
  alice_sum _ := effect_sum .L _ (alice_complete _)
  bob_sum _ := effect_sum .R _ (bob_complete _ _)
  comm _ _ _ _ := commute _ _ _ _ _ _

/-- SQUARES.md §2. No assumption on the size of the coefficient group. -/
theorem perfect : Statement := by
  intro G _ j hne hj hc A B ra gate cb color box hm
  refine ⟨H G, inferInstance, inferInstance, inferInstance,
    strategy j hne ra gate cb color box,?_⟩
  intro x y a b h
  have h0 := forbidden_zero j hj hc _ _ _ _ _ (hm y) a b h
  simp only [CoStrategy.corr,strategy,h0,inner_zero_right,Complex.zero_re]

#print axioms forbidden_zero
#print axioms strategy
#print axioms perfect

end
end MIPStar.Connes.Win
