import Connes.GapFormal.QuadGroup

/-! costpower.tex eq:quadratic. Sampling interface and the actual all-win verifier. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {D T O H X Y A B I J L R : Type}


/-- Indicator that all positions of the screen pass (eq:quadratic). -/
def hit (s : T → D) (b : D → Bool) : ℝ := if ∀ t, b (s t) = true then 1 else 0

/-- Number of failures on the complement (eq:quadratic). -/
def count [Fintype O] (u : O → D) (b : D → Bool) : ℝ :=
  ∑ a, if b (u a) then (0:ℝ) else 1

/-- Incidence inequality on a fixed outcome of the complete game (eq:quadratic). -/
structure Screen (H D T O : Type) [Fintype H] [Fintype O] (c : ℝ) where
  μ : Draw H
  see : H → T → D
  rest : H → O → D
  bound : ∀ b, μ.E (fun h => hit (see h) b * count (rest h) b) ≤
    c * (1-μ.E (fun h => hit (see h) b))

/-- Refreshing independent addresses inside a fixed restriction (eq:quadratic). -/
structure Refill [Fintype I] [Nonempty I] [Fintype X] [Nonempty X]
    (s : T → D) (u : O → D) (x : I → D → X) (L : Type) [Fintype L] where
  p : Draw L
  go : I → L → I
  fixed : ∀ i l t, x (go i l) (s t) = x i (s t)
  steady : ∀ f, (Draw.uniform I).E (fun i => p.E fun l => f (go i l)) =
    (Draw.uniform I).E f
  fresh : ∀ i, Letters p (fun a l => x (go i l) (u a))

/-- Boolean profile of all completed comparisons (eq:quadratic). -/
def profile (G : Game X Y A B) (x : I → D → X) (y : J → D → Y)
    (i : I) (j : J) (a : D → A) (b : D → B) (d : D) :=
  G.V (x i d) (y j d) (a d) (b d)

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- The whole power is a game on the two independent addresses (eq:quadratic). -/
def game (G : Game X Y A B) (x : I → D → X) (y : J → D → Y) :=
  freeGame fun i j a b => decide (∀ d, profile G x y i j a b d = true)

/-- Independent uniform questions make the constructed game free (eq:quadratic). -/
lemma uniform (V : I → J → A → B → Bool) : Free (freeGame V) := by
  intro i j
  rw [Game.μ,free_total,div_one]
  rfl

omit [Nonempty I] [Nonempty J] in
/-- Lift the base comparison to the all-coordinates acceptance predicate (eq:quadratic). -/
lemma comparison (G : Game X Y A B) (cmp : Comparison G)
    [Fintype D] (x : I → D → X) (y : J → D → Y) :
    Comparison (game G x y) := by
  obtain ⟨K,_,s,t,e⟩ := cmp
  refine ⟨D → K,inferInstance,fun i j a d => s (x i d) (y j d) (a d),
    fun i j b d => t (x i d) (y j d) (b d),?_⟩
  intro i j a b
  simp only [game,freeGame,profile,decide_eq_true_eq,e,funext_iff]

omit [Nonempty I] [Nonempty J] in
/-- Preserve the commuting witness data when lifting to all sites (eq:quadratic). -/
theorem mirrored (G : Game X Y A B) (m : Mirrors G.V)
    [Fintype D] (x : I → D → X) (y : J → D → Y) :
    Mirrors (game G x y).V := by
  obtain ⟨Z,E,_,S,u,w,f,g,e⟩ := m
  let l := Fintype.equivFin D
  refine ⟨_,_,_,S.pow (Fintype.card D),fun i a => u (x i (l.symm a)),
    fun j a => w (y j (l.symm a)),fun i a d => f (x i d) (a (l d)),
    fun j b d => g (y j d) (b (l d)),?_⟩
  intro i j a b h
  simp only [game,freeGame,decide_eq_true_eq,profile]
  intro d
  apply e
  simpa only [Equiv.symm_apply_apply] using S.proj h (l d)

#print axioms uniform
#print axioms comparison
#print axioms mirrored
end MIPStar.GapFormal.Power
