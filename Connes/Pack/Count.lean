import Connes.Pack.Game
import Connes.ClipCount

/-! Count the support after all row and column identifications.
Rowwise deduplication keeps the finite reductions local. -/
namespace MIPStar.Connes.Pack

open Square
variable {d w b : ℕ} (s : Layout d w) (f : Fin w → View d)

def edges (line : Fin d → List (Fin b)) :=
  (List.finRange d).flatMap fun x => (line x).map (Prod.mk x)

theorem edges_mem (line : Fin d → List (Fin b)) (x : Fin d) (y : Fin b) :
    (x,y) ∈ edges line ↔ y ∈ line x := by
  simp [edges]

theorem edges_distinct {line : Fin d → List (Fin b)} (h : ∀ x, (line x).Nodup) :
    (edges line).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    exact (h x).map (fun _ _ e => (Prod.mk.inj e).2)
  · refine (List.nodup_finRange d).imp ?_
    intro i j e t a b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,z⟩ := List.mem_map.mp b
    exact e (Prod.mk.inj z).1.symm

theorem old_mem (i : Fin (d*2)) (y : Fin w) :
    (i,y) ∈ (Clip.rules s).map Rule.asks ↔ y ∈ Clip.addresses (s i) := by
  rw [Clip.rules,List.map_flatMap]
  simp only [Clip.line_map]
  simp

theorem old_error {r : Clip.Check (d*2) w} (e : r ∈ Clip.rules s) :
    ∃ i j, (liftRule r).accept i j = false := by
  by_contra h
  have g := Clip.relevant e
  rw [Rule.relevant,Bool.not_eq_true',Bool.eq_false_iff] at g
  apply g
  apply List.all_eq_true.mpr
  intro a _
  obtain ⟨i,rfl⟩ := fold_surj (branch r.x) a
  exact List.all_eq_true.mpr fun b _ => Bool.eq_true_of_not_eq_false fun p => h ⟨i,b,p⟩

def row (x : Fin d) :=
  (Clip.addresses (s (pos x 0)) ++ Clip.addresses (s (pos x 1))).dedup

theorem row_mem (x : Fin d) (y : Fin w) :
    y ∈ row s x ↔ ∃ r ∈ Clip.rules s, place r.x = x ∧ r.y = y := by
  rw [row,List.mem_dedup,List.mem_append,← old_mem,← old_mem]
  constructor
  · rintro (h|h) <;> obtain ⟨r,t,z⟩ := List.mem_map.mp h <;>
      obtain ⟨e,k⟩ := Prod.mk.inj z <;> exact ⟨r,t,by rw [e,place_pos],k⟩
  · rintro ⟨r,t,rfl,rfl⟩
    have h : (pos (place r.x) (branch r.x),r.y) ∈ (Clip.rules s).map Rule.asks := by
      rw [pos_place]
      exact List.mem_map.mpr ⟨r,t,rfl⟩
    rcases yes_no (branch r.x) with e|e
    · exact .inl (e ▸ h)
    · exact .inr (e ▸ h)

theorem sheet_mem (x : Fin d) (y : Fin w) :
    (x,y) ∈ (sheet s).pairs ↔ y ∈ row s x := by
  rw [row_mem]
  constructor
  · intro h
    obtain ⟨r,t,e⟩ := List.mem_map.mp (List.mem_dedup.mp h)
    obtain ⟨q,u,rfl⟩ := List.mem_map.mp (List.mem_filter.mp t).1
    exact ⟨q,u,Prod.mk.inj e⟩
  · rintro ⟨r,t,rfl,rfl⟩
    obtain ⟨i,j,u⟩ := old_error s t
    exact (Rule.fails _ _ _ (lifted s t) u).1

theorem sheet_length : (sheet s).pairs.length = (edges (row s)).length := by
  have g : (edges (row s)).Nodup := edges_distinct (fun _ => List.nodup_dedup _)
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) g).mpr
  rintro ⟨x,y⟩
  exact (sheet_mem s x y).trans (edges_mem _ _ _).symm

#print axioms sheet_length
end MIPStar.Connes.Pack
