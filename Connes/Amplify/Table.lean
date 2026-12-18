module

public import LeanMipstar.Game.Basic

@[expose] public section
/-! An executable table from functions on four finite ordinals. Weight
entries include the zeros, making the list length exact. -/
namespace MIPStar.Connes.Amplify
variable {l r a b : ℕ}

def pairs (l r : ℕ) := (List.finRange l).product (List.finRange r)

def code (p : Fin l × Fin r) (q : Fin a × Fin b) : ℕ × ℕ × ℕ × ℕ :=
  (p.1.val,p.2.val,q.1.val,q.2.val)

def table (w : Fin l → Fin r → ℕ) (v : Fin l → Fin r → Fin a → Fin b → Bool) : CGame where
  nX := l
  nY := r
  nA := a
  nB := b
  weights := (pairs l r).map fun p => (p.1.val,p.2.val,w p.1 p.2)
  wins := (((pairs l r).product (pairs a b)).filter fun t =>
    v t.1.1 t.1.2 t.2.1 t.2.2).map fun t => code t.1 t.2

private theorem only_one {I : Type} {s : List I} (h : s.Nodup) (f : I → Bool) (i : I)
    (hi : i ∈ s) (hv : ∀ j, f j = true ↔ j = i) : s.filter f = [i] := by
  have hn := h.filter f
  have he (j : I) : j ∈ s.filter f ↔ j = i := by
    rw [List.mem_filter,hv]
    exact ⟨And.right,fun e => ⟨e.symm ▸ hi,e⟩⟩
  generalize s.filter f = u at hn he ⊢
  cases u with
  | nil => exact False.elim (by simpa using (he i).mpr rfl)
  | cons j t =>
    have hj := (he j).mp List.mem_cons_self
    subst j
    have ht : t = [] := by
      cases t with
      | nil => rfl
      | cons x l =>
        have hx := (he x).mp (by simp)
        subst x
        simp at hn
    rw [ht]

variable (w : Fin l → Fin r → ℕ) (v : Fin l → Fin r → Fin a → Fin b → Bool)

theorem table_size : (table w v).weights.length = l*r := by
  simp only [table,List.length_map]
  exact (List.length_product (List.finRange l) (List.finRange r)).trans (by simp)

theorem table_weight (x : Fin l) (y : Fin r) :
    (table w v).weight x y = w x y := by
  unfold CGame.weight table
  dsimp only
  rw [List.filter_map]
  have h : (pairs l r).Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  have hi : (x,y) ∈ pairs l r := by simp [pairs]
  rw [only_one h _ (x,y) hi]
  · simp
  · rintro ⟨u,z⟩
    simp [Fin.ext_iff]

theorem table_accept (x : Fin l) (y : Fin r) (u : Fin a) (z : Fin b) :
    (table w v).toGame.V x y u z = v x y u z := by
  apply Bool.eq_iff_iff.mpr
  simp only [CGame.toGame,table,decide_eq_true_eq,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨⟨i,j⟩,m,n⟩,⟨_,h⟩,he⟩
    have hk : i=x ∧ j=y ∧ m=u ∧ n=z := by simpa [code,Fin.ext_iff] using he
    rcases hk with ⟨rfl,rfl,rfl,rfl⟩
    exact h
  · intro h
    exact ⟨((x,y),(u,z)),⟨by simp [pairs],h⟩,rfl⟩

#print axioms table_weight
#print axioms table_accept
end MIPStar.Connes.Amplify
