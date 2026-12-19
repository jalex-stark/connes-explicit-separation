import Connes.Phase3Wing.HeddlePayment

/-! Ordinary rows of the moved-row game retain coarse rectangles.
Each moved face also has a sign witness from its two companion tests. -/
namespace MIPStar.Connes.Phase3Wing.Heddle
open Square Matrix AltPort Finset Mux Phase3Small Phase3Gap Weft
open Tradeoff.Single
open Double (bitA)
open Win (sign)
open Twill (Echo)
noncomputable section
variable {a b n m l t d k : ℕ} {p : Plan a b l (m+t)} {s : Weft.Layout n l t}
  {c : Board n m} {T : Rect d k} {δ θ ε : ℝ} {r : Mask (Fin a) (Fin b)}
  {P : SlotA a → Meter I d} {Q : SlotB b → Meter I k} {v : p.Valid (s.board c)}

structure Receipt (s : Layout n l t) (c : Board n m)
    (u : Weft.Trial (s.board c) T ε) (θ : ℝ) : Prop where
  pos : 0 ≤ θ
  whole : ∀ i y, y ∈ c.choices (s.origin i) →
    (∑ a,∑ b, if c.check (s.origin i) y a b then 0 else
      size ((u.P i).P a*T*(u.Q (Fin.castAdd t y)).P b)^2) ≤ (5*θ)^2
  box : ∀ i y, c.row (s.origin i) = none → y ∈ c.choices (s.origin i) →
    ∀ (j : J) (v : Bool) (b : I), (∀ a, sign a j = v → c.check (s.origin i) y a b = false) →
      size (part (u.P i) j v * T * (u.Q (Fin.castAdd t y)).P b) ≤ θ
  mirror : ∀ i y, c.row (s.origin i) = none → s.uses i y = true →
    ∀ (j : J), (∀ a b, (s.moved y).test i a b = true → sign a j = sign b j) →
      Square.Close θ (part (u.P i) j true * T) (T * part (u.Q (Fin.natAdd m y)) j true)

theorem part_obs (A : Meter I d) (j : J) (u : Bool) :
    part (obs A) j u = (A.post (bitA j)).P u := by
  rw [part,show (fun i : I => sign i j == u) = (fun i => decide (bitA j i = u)) by
    funext i; cases u <;> unfold bitA <;> cases sign i j <;> rfl,observed]

theorem ordinary {P' : Fin l → Meter I d} {Q' : Fin (m+t) → Meter I k}
    (e : Errors (Omit s c) (s.board c).check P' Q' T δ)
    (i : Fin l) (y : Fin m) (hy : y ∈ c.choices (s.origin i))
    (neg : c.row (s.origin i) ≠ some 0) (hh : δ ≤ θ) :
    (∑ a,∑ b, if c.check (s.origin i) y a b then 0 else
      size ((obs (P' i)).P a*T*(obs (Q' (Fin.castAdd t y))).P b)^2) ≤ (5*θ)^2 := by
  apply le_trans (b:=∑ _ : I,∑ _ : I, θ^2)
  · refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    split
    · exact sq_nonneg _
    rename_i h
    have z := e.hit i (Fin.castAdd t y) ⟨neg,s.known c i y hy⟩ id id a b (by
      intro u w hu hw
      rw [s.compare c _ _ hy]
      change u = a at hu
      change w = b at hw
      rw [hu,hw]
      exact Bool.eq_false_iff.mpr h)
    exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (z.trans hh) 2
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linarith only [sq_nonneg θ]

set_option maxHeartbeats 2000000 in
theorem paid (w : Single p s c)
    (e : Errors ((grid p (s.board c) v).pass r) (p.board (s.board c)) P Q T δ)
    (u : Echo ((grid p (s.board c) v).pass r) (p.board (s.board c)) P Q T θ)
    (z : ∀ i j, j ∈ (s.board c).choices i → covers p r i j) (h : δ ≤ θ) :
    Receipt s c (u.payload e z) θ := by
  have raw := rest w e z
  refine ⟨u.pos,?_,?_,?_⟩
  · intro i y hy
    by_cases q : c.row (s.origin i) = some 0
    · exact center u z i y hy q
    exact ordinary raw i y hy q h
  · intro i y q hy j t' b bad
    change size (part (obs _) _ _*T*(obs _).P _) ≤ _
    rw [part_obs]
    apply le_trans _ h
    apply raw.hit i (Fin.castAdd t y) ⟨by simp [q],s.known c i y hy⟩ (bitA j) id t' b
    intro a o ha ho
    rw [s.compare c i y hy,show o = b from ho,bad _ ha]
  · intro i y q hy j ok
    change Square.Close θ (part (obs _) _ _*T) (T*part (obs _) _ _)
    rw [part_obs,part_obs]
    let l := Fin.natAdd m y
    have hj : l ∈ (s.board c).choices i := s.used c i y hy
    have eq : p.pass i l = p.x i := by_contra (fun ne => by simpa [q] using w i l ne)
    obtain ⟨hu,hc,_⟩ := v.all i l hj
    rw [← eq]
    apply u.read_bit (z i l hj).1 hc hu (v.last l) (bitA j) (bitA j) _ true
    intro a b e0
    rw [s.sent] at e0
    exact ok a b e0

#print axioms paid
end
end MIPStar.Connes.Phase3Wing.Heddle
