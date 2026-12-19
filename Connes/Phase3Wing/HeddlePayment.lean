import Connes.Phase3Wing.HeddleBit

/-! Copied slots are allowed on the first square row. Its complete
acceptance predicate compares a single sign, including for side tests. -/
namespace MIPStar.Connes.Phase3Wing.Heddle
open Square Matrix AltPort Finset Mux Phase3Small Phase3Gap
open Tradeoff.Single
open Double (bitA)
open Win (sign gray side ends colsign)
open Twill (Echo)
noncomputable section
variable {a b n m l t d k : ℕ} {p : Plan a b l (m+t)} {s : Weft.Layout n l t}
  {c : Board n m} {T : Rect d k} {δ θ : ℝ} {r : Mask (Fin a) (Fin b)}
  {P : SlotA a → Meter I d} {Q : SlotB b → Meter I k} {v : p.Valid (s.board c)}

def Single (p : Plan a b l (m+t)) (s : Weft.Layout n l t) (c : Board n m) : Prop :=
  ∀ i j, p.pass i j ≠ p.x i → c.row (s.origin i) = some 0

instance : Decidable (Single p s c) := by unfold Single; infer_instance

theorem plain (A : Meter I d) (u : I) : ((A.post id).P u) = A.P u := by
  simp [Meter.post,Meter.bunch]

theorem plain_obs (A : Meter I d) (u : I) : (obs A).P u = A.P u := plain _ _

theorem endpoint : ∀ (j : J) (a b : I),
    decide (gray a = (ends j (side none b)).1 ∨ gray a = (ends j (side none b)).2) =
      (sign a j == (sign b 0 ^^ decide (j=1))) := by decide +kernel

theorem single_sign {x : Fin n} (h : c.row x = some 0) (y : Fin m) :
    ∃ (j : J) (g : Bits), ∀ i b, c.check x y i b = (bitA j i == g b) := by
  cases e : c.col y with
  | some j =>
    refine ⟨j,fun b => colsign b j 0,?_⟩
    simp [Board.check,h,e,bitA]
  | none =>
    refine ⟨c.color y,fun b => sign b 0 ^^ decide (c.color y=1),?_⟩
    simpa [Board.check,h,e,bitA] using endpoint (c.color y)

theorem parity_loss (A : Meter I d) (B : Meter I k) {f g : Bits} {V : I → I → Bool}
    (h : ∀ a b, V a b = (f a == g b)) :
    (∑ i,∑ j, if V i j then 0 else size ((obs A).P i*T*(obs B).P j)^2) =
      size ((A.post f).P true*T - T*(B.post g).P true)^2 := by
  rw [split_norm,coarse_sq,coarse_sq,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [h,plain_obs,plain_obs]
  cases f i <;> cases g j <;> simp

abbrev Omit (s : Weft.Layout n l t) (c : Board n m) : Mask (Fin l) (Fin (m+t)) :=
  fun i j => c.row (s.origin i) ≠ some 0 ∧ j ∈ (s.board c).choices i

theorem rest (w : Single p s c)
    (e : Errors ((grid p (s.board c) v).pass r) (p.board (s.board c)) P Q T δ)
    (z : ∀ i j, j ∈ (s.board c).choices i → covers p r i j) :
    Errors (Omit s c) (s.board c).check (fun i => P (p.x i)) (fun j => Q (p.y j)) T δ := by
  refine ⟨e.pos,?_⟩
  intro U V _ _ _ _ i j h f g u b bad
  obtain ⟨hu,hc,_⟩ := v.all i j h.2
  have eq : p.pass i j = p.x i := by_contra (fun ne => h.1 (w i j ne))
  rw [← eq]
  apply e.hit _ _ ⟨(z i j h.2).1,hc⟩ f g u b
  intro l t hl ht
  simp only [Plan.board,hu,v.last,bad l t hl ht]

theorem center (u : Echo ((grid p (s.board c) v).pass r) (p.board (s.board c)) P Q T θ)
    (z : ∀ i j, j ∈ (s.board c).choices i → covers p r i j)
    (i : Fin l) (y : Fin m) (hy : y ∈ c.choices (s.origin i)) (h : c.row (s.origin i) = some 0) :
    (∑ a,∑ b, if c.check (s.origin i) y a b then 0 else
      size ((obs (P (p.x i))).P a*T*(obs (Q (p.y (Fin.castAdd t y)))).P b)^2) ≤ (5*θ)^2 := by
  let j := Fin.castAdd t y
  have hj : j ∈ (s.board c).choices i := s.known c i y hy
  obtain ⟨u0,h0,_⟩ := v.all i j hj
  obtain ⟨w,g,q⟩ := single_sign h y
  rw [parity_loss (h:=q)]
  have mer := u.read_bit (z i j hj).1 h0 u0 (v.last j) (bitA w) g
    (by intro a b e; rw [s.compare c i y hy,q,beq_iff_eq] at e; exact e) true
  have b := (copy u i j hj (z i j hj) w).trans mer
  exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (b.mono (by linarith)) 2

#print axioms center
#print axioms rest
end
end MIPStar.Connes.Phase3Wing.Heddle
