module

public import Connes.SquareGame
public import Connes.SquareScore
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
/-! Finite tests with arbitrary computable coordinates, exported as
literal lists in the trusted CGame convention. Multiplicity is weight. -/
namespace MIPStar.Connes

open Finset Square

structure FiniteSpec (n m a b : ℕ) (X Y : Type) where
  x : X ≃ Fin n
  y : Y ≃ Fin m
  pairs : List (X × Y)
  test : X → Y → Fin a → Fin b → Bool

namespace FiniteSpec

variable {n m a b : ℕ} {X Y : Type} (s : FiniteSpec n m a b X Y)

def encode (t : X × Y) := (s.x t.1,s.y t.2)

def wins (t : X × Y) :=
  (List.finRange a).flatMap fun i =>
    ((List.finRange b).filter (s.test t.1 t.2 i)).map fun j =>
      ((s.x t.1).val,(s.y t.2).val,i.val,j.val)

def game : CGame where
  nX := n
  nY := m
  nA := a
  nB := b
  weights := (s.pairs.map s.encode).map (fun t => (t.1.val,t.2.val,1))
  wins := s.pairs.flatMap s.wins

theorem mass : s.game.weights.length = s.pairs.length := by
  simp only [game,List.length_map]

noncomputable section
abbrev played : Game (Fin n) (Fin m) (Fin a) (Fin b) := s.game.toGame

theorem win (x : X) (y : Y) (u : Fin a) (v : Fin b) :
    s.played.V (s.x x) (s.y y) u v = true ↔
      (x,y) ∈ s.pairs ∧ s.test x y u v = true := by
  change decide (((s.x x).val,(s.y y).val,u.val,v.val) ∈ s.pairs.flatMap s.wins) = true ↔ _
  simp only [decide_eq_true_eq,List.mem_flatMap,List.mem_map,List.mem_filter,wins,
    Prod.mk.injEq,Fin.val_inj,Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨⟨p,q⟩,e,t,_,w,⟨_,h⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨e,h⟩
  · rintro ⟨e,h⟩
    exact ⟨(x,y),e,u,by simp,v,⟨by simp,h⟩,rfl,rfl,rfl,rfl⟩

theorem weight (x : Fin n) (y : Fin m) :
    s.played.w x y = ((s.pairs.map s.encode).count (x,y) : ℝ) := by
  change (s.game.weight x.val y.val : ℝ) = _
  congr 1
  unfold CGame.weight
  change ((((s.pairs.map s.encode).map (fun t => (t.1.val,t.2.val,(1 : ℕ)))).filter
    (fun e => e.1 = x.val ∧ e.2.1 = y.val)).map fun e => e.2.2).sum = _
  induction s.pairs.map s.encode with
  | nil => simp
  | cons u l h =>
    rcases u with ⟨v,w⟩
    simp only [List.map_cons,List.filter_cons,decide_eq_true_eq,Fin.val_inj,
      List.count_cons,beq_iff_eq,Prod.mk.injEq]
    split_ifs <;> simp_all only [List.map_cons,List.sum_cons,zero_add,add_comm]

theorem total : s.played.total = s.pairs.length := by
  simp only [Game.total,weight,Board.sum_count,List.length_map]

theorem present (x : X) (y : Y) :
    0 < s.played.w (s.x x) (s.y y) ↔ (x,y) ∈ s.pairs := by
  rw [weight,Nat.cast_pos,List.count_pos_iff]
  simp [List.mem_map,encode]

theorem one_le (x : X) (y : Y) (h : (x,y) ∈ s.pairs) :
    1 ≤ s.played.w (s.x x) (s.y y) := by
  rw [weight]
  exact_mod_cast List.count_pos_iff.mpr
    (show (s.x x,s.y y) ∈ s.pairs.map s.encode from List.mem_map.mpr ⟨(x,y),h,rfl⟩)

theorem event {p : Corr (Fin n) (Fin m) (Fin a) (Fin b)} (hp : p.IsProb)
    {x : X} {y : Y} (h : (x,y) ∈ s.pairs) {u : Fin a} {v : Fin b}
    (e : s.test x y u v = false) :
    p (s.x x) (s.y y) u v ≤ s.pairs.length * (1-s.played.winProb p) := by
  have q : 0 < s.played.total := by
    rw [total]; exact_mod_cast List.length_pos_of_mem h
  have g := event_le q.ne' hp (s.x x) (s.y y) u v (by
    rw [Bool.eq_false_iff]
    intro k
    have v := ((s.win x y u v).mp k).2
    rw [e] at v
    contradiction)
  rw [Game.μ,div_mul_eq_mul_div,div_le_iff₀ q,mul_comm _ s.played.total,s.total] at g
  exact (le_mul_of_one_le_left (hp.nonneg _ _ _ _) (s.one_le x y h)).trans g

theorem perfect {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoStrategy (Fin n) (Fin m) (Fin a) (Fin b) H) (h : 0 < s.pairs.length)
    (p : ∀ x y, (x,y) ∈ s.pairs → ∀ i j, s.test x y i j = false →
      S.corr (s.x x) (s.y y) i j = 0) : s.game.coValue = 1 := by
  have e : s.played.winProb S.corr = 1 := by
    apply perfect_score (by rw [s.total]; exact (Nat.cast_pos.mpr h).ne') S.corr_isProb
    intro i j v u w bad
    obtain ⟨x,rfl⟩ := s.x.surjective i
    obtain ⟨y,rfl⟩ := s.y.surjective j
    have k := (s.present x y).mp v
    apply p _ _ k
    by_contra! g
    have t := (s.win x y u w).mpr ⟨k,by simpa using g⟩
    rw [bad] at t
    contradiction
  exact le_antisymm s.played.coValue_le_one (e.ge.trans (s.played.le_coValue S))

#print axioms total
#print axioms event
#print axioms perfect

end
end FiniteSpec
end MIPStar.Connes
