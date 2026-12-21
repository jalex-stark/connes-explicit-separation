import Deprecated.Connes.Phase3Gap.BranchTurn

/-! Average the two orders of the recovered measurement and restore the
four-answer board. Only the commutator estimate uses the conditional pin. -/
namespace MIPStar.Connes.Phase3Gap.Branch
open Square Matrix AltPort Finset Weft Phase3Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {z : Fin t → Fin m × J} {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

theorem transfer_sq (u : Weft.Trial (play s c) T ε)
    (x : Fin n) {y : Fin m} {a b : I} (r : c.row x = none) (e : c.check x y a b = false)
    {f : Face l} (h : f.Match c x (s.origin f.index)) (q : c.color y = f.axis) :
    size (readBit u.P f a*T*(u.Q (Fin.castAdd t y)).P b)^2 ≤ 2*(ε/32)^2 := by
  have w := sampled_of_bad h.1 (pin_bad r e h q (v := a) rfl)
  apply part_bound
  intro i p
  exact ordinary u _ _ w i b (pin_bad r e h q p)

theorem face_cost (u : Weft.Trial (play s c) T ε)
    {x : Fin n} {y : Fin m} (r : c.row x = none)
    {f z : Face l} (h : f.Match c x (s.origin f.index)) (q : c.color y = f.axis)
    (e : f.axis ≠ z.axis)
    (w : size (comm (u.P f.index) (u.P z.index) f.axis z.axis T)^2 ≤ 37^2*(ε/32)^2) :
    loss u.P f z T (u.Q (Fin.castAdd t y)) (c.check x y) ≤ (11*ε/8)^2 := by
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
    · exact fun a ha => transfer_sq u x r ha h q
  have z' := sum_le_sum (s:=univ) fun b _ => a b
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,← Energy.cols Q X] at z'
  change size X^2 ≤ _ at w
  unfold loss
  rw [sum_comm]
  unfold Q at z'
  linarith only [z',w,sq_nonneg ε]

theorem row_cost (g : s.Valid c) (cert : ready s c z) (u : Weft.Trial (play s c) T ε)
    (i : Fin t) (y : Fin m) :
    let r := s.moved i
    loss u.P r.first r.last T (u.Q (Fin.castAdd t y)) (c.check r.old y) ≤ (11*ε/8)^2 := by
  dsimp only
  obtain ⟨r,e,f,z1,touched⟩ := g.rows i
  by_cases bad : ∃ a b, c.check (s.moved i).old y a b = false
  · obtain ⟨a,b,w⟩ := bad
    have h : size (comm (u.P (s.moved i).first.index) (u.P (s.moved i).last.index)
        (s.moved i).first.axis (s.moved i).last.axis T)^2 ≤ 37^2*(ε/32)^2 := by
      exact turn u cert i
    rcases touched _ _ (active r w) with q|q
    · exact face_cost u r f q e h
    · rw [loss_comm]
      apply face_cost u r z1 q e.symm
      rw [← size_neg]
      simpa only [Phase3Weft.comm,Phase3Weft.delta,neg_sub] using h
  · push Not at bad
    have yes (a b : I) : c.check (s.moved i).old y a b = true := by
      cases w : c.check (s.moved i).old y a b <;> simp_all
    simp only [loss,yes,if_true,sum_const_zero]
    exact sq_nonneg _

def balanced (g : s.Valid c) (u : Weft.Trial (play s c) T ε) (ht : size T = 1) :
    QStrategy (Fin n) (Fin m) I I (Fin d) (Fin k) where
  ψ := Trit.vec T
  norm_ψ := Trit.normalized ht
  alice x := average (measurement _ (operator_sum g u.P (s.restore x)))
    (measurement _ (flipped_sum g u.P (s.restore x)))
  bob y := measurement _ (transpose_sum (u.Q (Fin.castAdd t y)))

theorem balanced_corr (g : s.Valid c) (u : Weft.Trial (play s c) T ε)
    (ht : size T = 1) (x : Fin n) (y : Fin m) (a b : I) :
    (balanced g u ht).corr x y a b =
      entry s u.P (s.restore x) a T ((u.Q (Fin.castAdd t y)).P b) :=
  half_probability _ _ _ _

theorem payload_cost (g : s.Valid c) (cert : ready s c z) (u : Weft.Trial (play s c) T ε)
    (x : Fin l ⊕ Fin t) (y : Fin m) (h : y ∈ c.choices (s.source x)) :
    (∑ a, ∑ b, if c.check (s.source x) y a b then 0 else
      entry s u.P x a T ((u.Q (Fin.castAdd t y)).P b)) ≤ (11*ε/8)^2 := by
  cases x with
  | inr i => exact row_cost g cert u i y
  | inl x =>
    apply le_trans (b:=∑ _a : I, ∑ _b : I, (ε/32)^2)
    · refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split
      · exact sq_nonneg _
      · rename_i bad
        have e := ordinary u x y h a b (Bool.eq_false_iff.mpr bad)
        let z := size ((u.P x).P a*T*(u.Q (Fin.castAdd t y)).P b)
        change (z^2+z^2)/2 ≤ _
        rw [show (z^2+z^2)/2 = z^2 by ring]
        apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
        change z ≤ ε/32
        unfold z
        linarith only [e]
    · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [sq_nonneg ε]

theorem total_loss (g : s.Valid c) (cert : ready s c z) (u : Weft.Trial (play s c) T ε)
    (ht : size T = 1) (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) :
    (∑ a, ∑ b, if c.check x y a b then 0 else (balanced g u ht).corr x y a b)
      ≤ (11*ε/8)^2 := by
  have p := payload_cost g cert u (s.restore x) y (by rw [g.covers]; exact h)
  rw [g.covers] at p
  simp_rw [balanced_corr]
  exact p

theorem recover (g : s.Valid c) (cert : ready s c z) (u : Weft.Trial (play s c) T ε) (ht : size T = 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (11*ε/4)) := by
  obtain ⟨D,K,_,_,Y,P,Q,e,hp,hq,r⟩ := Dilate.rectangular (balanced g u ht)
  have p := u.pos
  refine ⟨D,K,Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y h a b mask _ good
  rw [show 11*ε/4/2 = 11*ε/8 by ring]
  apply Square.restricted _ (by positivity) a b mask good
  unfold Energy.Budget
  change (∑ i, ∑ j, if c.check x y i j then 0 else size (P x i*Y*Q y j)^2) ≤ _
  apply le_trans _ (total_loss g cert u ht x y h)
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact r x y i j

open Crown in
theorem forces {C : ℝ} {b : ℕ} (g : s.Valid c) (cert : ready s c z)
    (read : Point.Reading c C) (hc : 11*C ≤ 4*2^b) : Point.Forces (play s c) b := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := recover g cert u ht
  apply read q w
  have a := mul_le_mul_of_nonneg_right hc u.pos
  refine le_trans (b:=2^b*ε) (by linarith only [a]) ?_
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

#print axioms row_cost
#print axioms recover
#print axioms forces
end
end MIPStar.Connes.Phase3Gap.Branch
