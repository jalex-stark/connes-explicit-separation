import Connes.Phase3Gap.ReefTurn

/-! Check that the conditional signs in Alice’s retained rows never weaken
the comparisons needed to recover an omitted row. -/
namespace MIPStar.Connes.Phase3Gap.Reef
open Branch
open Square Matrix AltPort Finset Weft Phase3Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {col : Bay.Code (m+t) l} {code : Bay.Code l (m+t)} {z : Fin t → Fin m × J} {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

theorem transfer_sq (u : Weft.Trial (Bay.play (mute (play s c) col) code) T ε)
    (x : Fin n) {y : Fin m} {a b : I} (r : c.row x = none) (e : c.check x y a b = false)
    {f : Face l} (hc : clear c code col f) (h : f.Match c x (s.origin f.index)) (q : c.color y = f.axis) :
    size (readBit u.P f a*T*(u.Q (Fin.castAdd t y)).P b)^2 ≤ 2*(ε/32)^2 := by
  have w := sampled_of_bad h.1 (pin_bad r e h q (v := a) rfl)
  apply part_bound
  intro i p
  exact ordinary u hc q w i b (pin_bad r e h q p)

theorem face_cost (u : Weft.Trial (Bay.play (mute (play s c) col) code) T ε)
    {x : Fin n} {y : Fin m} (r : c.row x = none)
    {f z : Face l} (hc : clear c code col f) (h : f.Match c x (s.origin f.index)) (q : c.color y = f.axis)
    (e : f.axis ≠ z.axis)
    (w : size (comm (u.P f.index) (u.P z.index) f.axis z.axis T)^2 ≤ 15^2*(ε/32)^2) :
    Phase3Weft.loss u.P f z T (u.Q (Fin.castAdd t y)) (c.check x y) ≤ (9*ε/16)^2 := by
  let Q := u.Q (Fin.castAdd t y)
  let X := comm (u.P f.index) (u.P z.index) f.axis z.axis T
  have a (b : I) :
      6*(∑ a : I, if c.check x y a b then 0 else blend (readBit u.P f a) (readBit u.P z a) T (Q.P b))
        ≤ 30*(ε/32)^2 + 8*size (X * Q.P b)^2 := by
    refine column (P:=u.P f.index) (T:=T) (ε:=ε) e (Q.P b)
      (fun a => c.check x y a b) ?_ ?_ (u.P z.index)
    · intro a a' ha ha'
      rw [← q]
      exact reject_sign r b a a' ha ha'
    · exact fun a ha => transfer_sq u x r ha hc h q
  have z' := sum_le_sum (s:=univ) fun b _ => a b
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,← Energy.cols Q X] at z'
  change size X^2 ≤ _ at w
  unfold Phase3Weft.loss
  rw [sum_comm]
  unfold Q at z'
  linarith only [z',w,sq_nonneg ε]

theorem row_cost (g : s.Valid c) (cert : ready s c z) (check : safe s c code col z) (u : Weft.Trial (Bay.play (mute (play s c) col) code) T ε)
    (i : Fin t) (y : Fin m) :
    let r := s.moved i
    Phase3Weft.loss u.P r.first r.last T (u.Q (Fin.castAdd t y)) (c.check r.old y) ≤ (9*ε/16)^2 := by
  dsimp only
  obtain ⟨r,e,f,z1,touched⟩ := g.rows i
  by_cases bad : ∃ a b, c.check (s.moved i).old y a b = false
  · obtain ⟨a,b,w⟩ := bad
    have h : size (comm (u.P (s.moved i).first.index) (u.P (s.moved i).last.index)
        (s.moved i).first.axis (s.moved i).last.axis T)^2 ≤ 15^2*(ε/32)^2 := by
      exact turn u cert check i
    rcases touched _ _ (active r w) with q|q
    · exact face_cost u r (check i).1 f q e h
    · rw [loss_comm]
      apply face_cost u r (check i).2.1 z1 q e.symm
      rw [← size_neg]
      simpa only [Phase3Weft.comm,Phase3Weft.delta,neg_sub] using h
  · push Not at bad
    have yes (a b : I) : c.check (s.moved i).old y a b = true := by
      cases w : c.check (s.moved i).old y a b <;> simp_all
    simp only [Phase3Weft.loss,yes,if_true,sum_const_zero]
    exact sq_nonneg _

#print axioms row_cost
end
end MIPStar.Connes.Phase3Gap.Reef
