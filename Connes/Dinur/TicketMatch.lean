import Connes.Dinur.Ticket

/-! Pointwise witness for the hypothesis of the matching exposure lemma. -/
namespace MIPStar.Connes.Dinur.Ticket
open Square Win Fold65

def Matching (V : I → I → Bool) :=
  ∃ f g : I → K × Bool, ∀ a b, V a b = true ↔ f a = g b

theorem trivial_test : Matching (fun _ _ => true) :=
  ⟨fun _ => (0,false),fun _ => (0,false),by simp⟩

theorem same_bit (f g : I → Bool) : Matching (fun a b => f a == g b) := by
  exact ⟨fun a => (0,f a),fun b => (0,g b),by simp⟩

theorem regular (x : Fin 65) (y : Fin 45) (h : ¬sampled x y = true) :
    Matching (table.check x y) := by
  unfold sampled splitPair at h
  simp only [bne_iff_ne,not_not] at h
  cases hr : table.row x with
  | some i =>
    cases hc : table.col y with
    | some t =>
      simpa only [Matching,Board.check,hr,hc] using
        (same_bit (fun a => sign a t) (fun b => colsign b t i))
    | none =>
      by_cases v : i = 0
      · refine ⟨fun a => (corner (table.color y) a,false),fun b => (side none b,false),?_⟩
        simp [Board.check,hr,hc,v,physical_partition]
      · simpa [Matching,Board.check,hr,hc,v] using trivial_test
  | none =>
    let j := table.color y
    have same (p : K) : (table.slot x j p).map Prod.fst = (table.slot x j 1).map Prod.fst := by
      fin_cases p
      · exact h
      · rfl
    by_cases yes : (table.slot x j 1).map Prod.fst = some y
    · let flip := fun p => ((table.slot x j p).map Prod.snd).getD false
      refine ⟨fun a => (0,sign a j),fun b => (0,sign b 1 ^^ flip (side (table.col y) b)),?_⟩
      intro a b
      have eq := (same (side (table.col y) b)).trans yes
      simp only [Board.check,hr]
      cases u : table.slot x j (side (table.col y) b) with
      | none => simp [u] at eq
      | some z =>
        rcases z with ⟨z,f⟩
        simp only [u,Option.map_some,Option.some.injEq] at eq
        subst z
        change table.slot x (table.color y) (side (table.col y) b) = some (y,f) at u
        simp [flip,j,u]
        cases f <;> simp
    · refine ⟨fun _ => (0,false),fun _ => (0,false),?_⟩
      intro a b
      have no : (table.slot x j (side (table.col y) b)).map Prod.fst ≠ some y := by
        rw [same]
        exact yes
      dsimp [j] at no
      simp only [Board.check,hr]
      cases u : table.slot x (table.color y) (side (table.col y) b) with
      | none => simp
      | some z =>
        rcases z with ⟨z,f⟩
        simp only [u,Option.map_some,Option.some.injEq] at no
        simp [Ne.symm no]

theorem matching (x : X) (y : Y) : Matching (check x y) := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      by_cases e : sampled x y = true
      · simpa only [Matching,check,e,if_true] using trivial_test
      · simpa only [Matching,check,if_neg e] using regular x y e
    | inr t =>
      by_cases e : x = row t
      · simpa only [Matching,check,if_pos e] using same_bit (fun a => sign a (col t)) boxBit
      · simpa only [Matching,check,if_neg e] using trivial_test
  | inr t =>
    cases y with
    | inl y =>
      by_cases h : col t = table.color y
      · refine ⟨fun a => release t y (side none a) (boxBit a) false,
          fun b => release t y (side (table.col y) b) (boxBit b) true,?_⟩
        simp only [check,if_pos h,patch,beq_iff_eq,implies_true]
      · simpa only [Matching,check,if_neg h] using trivial_test
    | inr u =>
      by_cases e : t = u
      · simpa only [Matching,check,if_pos e] using same_bit boxBit boxBit
      · simpa only [Matching,check,if_neg e] using trivial_test

#print axioms matching
end MIPStar.Connes.Dinur.Ticket
