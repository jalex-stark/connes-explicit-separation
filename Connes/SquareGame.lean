module

public import Connes.SquareBoard
public import LeanMipstar.Game.Basic

@[expose] public section
/-! LINEAR §1. A computable table. All winning tuples and all question
weights are finite lists of natural numbers in the trusted format. -/
namespace MIPStar.Connes.Square.Board

open Finset

variable {n m : ℕ} (c : Board n m)

/-- One entry per supported pair of questions, in row order. -/
def samples : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun x => (c.choices x).map (fun y => (x,y))

theorem sampled (x : Fin n) (y : Fin m) :
    (x,y) ∈ c.samples ↔ y ∈ c.choices x := by simp [samples]

/-- A winning entry, using the two Gray bit answers coded as naturals. -/
def winsAt (xy : Fin n × Fin m) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.finRange 4).flatMap fun a =>
    ((List.finRange 4).filter (fun b => c.check xy.1 xy.2 a b)).map
      (fun b => (xy.1.val,xy.2.val,a.val,b.val))

/-- Trusted finite game with unit weights. -/
def game : CGame where
  nX := n
  nY := m
  nA := 4
  nB := 4
  weights := c.samples.map (fun t => (t.1.val,t.2.val,1))
  wins := c.samples.flatMap c.winsAt

/-- The interpreted game, with its indices exposed for ease of use. -/
abbrev played : Game (Fin n) (Fin m) I I := c.game.toGame

theorem win_iff (x : Fin n) (y : Fin m) (a b : I) :
    c.played.V x y a b = true ↔ y ∈ c.choices x ∧ c.check x y a b = true := by
  change decide ((x.val,y.val,a.val,b.val) ∈ c.samples.flatMap c.winsAt) = true ↔ _
  simp only [decide_eq_true_eq, List.mem_flatMap,List.mem_map,List.mem_filter,winsAt,
    Prod.mk.injEq,Fin.val_inj]
  constructor
  · rintro ⟨⟨v,w⟩,e,t,_,u,⟨_,h⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨(c.sampled _ _).mp e,h⟩
  · rintro ⟨e,h⟩
    exact ⟨(x,y),(c.sampled _ _).mpr e,a,by simp,b,⟨by simp,h⟩,rfl,rfl,rfl,rfl⟩

theorem weight (x : Fin n) (y : Fin m) :
    c.played.w x y = (c.samples.count (x,y) : ℝ) := by
  change (c.game.weight x.val y.val : ℝ) = _
  congr 1
  unfold CGame.weight
  change (((c.samples.map (fun t => (t.1.val,t.2.val,(1 : ℕ)))).filter
    (fun e => e.1 = x.val ∧ e.2.1 = y.val)).map fun e => e.2.2).sum = _
  induction c.samples with
  | nil => simp
  | cons a l h =>
    rcases a with ⟨v,w⟩
    simp only [List.map_cons,List.filter_cons,decide_eq_true_eq,Fin.val_inj,
      List.count_cons,beq_iff_eq,Prod.mk.injEq]
    split_ifs <;> simp_all only [List.map_cons,List.sum_cons,zero_add,add_comm]

theorem sum_count (l : List (Fin n × Fin m)) :
    ∑ x : Fin n, ∑ y : Fin m, (l.count (x,y) : ℝ) = l.length := by
  induction l with
  | nil => simp
  | cons t l h =>
    simp only [List.count_cons,beq_iff_eq,Nat.cast_add,sum_add_distrib,h,List.length_cons,
      Nat.cast_one,Nat.cast_ite,Nat.cast_zero]
    rcases t with ⟨v,w⟩
    simp [ite_and]

theorem total : c.played.total = c.samples.length := by
  simp only [Game.total,weight,sum_count]

theorem total_pos : 0 < c.played.total := by
  rw [total]
  have h := (c.sampled _ _).mpr (c.first (c.Y 0))
  exact_mod_cast List.length_pos_of_mem h

theorem weight_pos (x : Fin n) (y : Fin m) :
    0 < c.played.w x y ↔ y ∈ c.choices x := by
  rw [weight,Nat.cast_pos,List.count_pos_iff,c.sampled]

theorem unit_le (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) : 1 ≤ c.played.w x y := by
  rw [weight]
  exact_mod_cast List.count_pos_iff.mpr ((c.sampled _ _).mpr h)

#print axioms win_iff
#print axioms total
#print axioms unit_le

end MIPStar.Connes.Square.Board
