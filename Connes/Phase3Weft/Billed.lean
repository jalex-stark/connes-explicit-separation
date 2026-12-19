import Connes.Phase3Weft.Charges

/-! A moved question pair can spend at most 8/3 of the total loss
measured in units of one entry of the sampling list. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Crown AltPort Finset Matrix
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {T : Rect d k} {ε : ℝ} {s : Layout n l t} {c : Board n m}
  {u : Weft.Trial (s.board c) T ε} {p : Corr (Fin l) (Fin (m+t)) I I}
set_option maxHeartbeats 1500000

theorem cost_column {i j : J} {P : Obs d} (e : i ≠ j) (V : M k) (w : I → Bool)
    (same : ∀ a b, w a = false → w b = false → sign a i = sign b i)
    {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ a, w a = false → size (part P i (sign a i)*T*V)^2 ≤ z) (R : Obs d) :
    6*(∑ a : I, if w a then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T V)
      ≤ 15*z + 8*size (comm P R i j T * V)^2 := by
  have val : ((32*Real.sqrt (z/2))/32)^2 = z/2 := by
    rw [mul_div_cancel_left₀ _ (by norm_num),Real.sq_sqrt (by positivity)]
  have v := column (P:=P) (T:=T) (ε:=32*Real.sqrt (z/2)) e V w same
    (by intro a ha; rw [val,mul_div_cancel₀ _ (by norm_num)]; exact h a ha) R
  rw [val] at v
  linarith only [v]

theorem hit_paid (hp : p.IsProb) (hr : Realizes u p)
    {x : Fin n} {y : Fin m} {a b : I} (r : c.row x = none) (e : c.check x y a b = false)
    {f : Face l} (h : f.Match c x (s.origin f.index)) (q : c.color y = f.axis) :
    size (readBit u.P f a*T*(u.Q (Fin.castAdd t y)).P b)^2 ≤
    ∑ v : I, if (s.board c).played.V f.index (Fin.castAdd t y) v b then 0
      else p f.index (Fin.castAdd t y) v b := by
  rw [readBit,Matrix.mul_assoc,part_energy]
  apply sum_le_sum
  intro v _
  by_cases eq : sign v f.axis = sign a f.axis
  · have w := pin_bad r e h q eq
    have hb := sampled_of_bad h.1 w
    have z : (s.board c).played.V f.index (Fin.castAdd t y) v b ≠ true := by
      intro ok
      have k := (((s.board c).win_iff _ _ _ _).mp ok).2
      rw [s.compare c _ y hb,w] at k
      contradiction
    rw [if_pos eq,if_neg z,← Matrix.mul_assoc]
    exact (hr _ _ _ _).le
  · rw [if_neg eq]
    exact ite_nonneg le_rfl (hp.nonneg _ _ _ _)

theorem paid_face (hp : p.IsProb) (hr : Realizes u p)
    {x : Fin n} {y : Fin m} {a b : I} (r : c.row x = none) (bad : c.check x y a b = false)
    {f z : Face l} (h : f.Match c x (s.origin f.index)) (q : c.color y = f.axis)
    (e : f.axis ≠ z.axis) (i : Fin t)
    (w : size (comm (u.P f.index) (u.P z.index) f.axis z.axis T)^2 ≤
      2*charge (s.board c) p (Fin.natAdd m i)) :
    3*loss u.P f z T (u.Q (Fin.castAdd t y)) (c.check x y) ≤ 8*bill (s.board c) p := by
  let Q := u.Q (Fin.castAdd t y)
  let X := comm (u.P f.index) (u.P z.index) f.axis z.axis T
  let D (b : I) := ∑ v : I, if (s.board c).played.V f.index (Fin.castAdd t y) v b
    then 0 else p f.index (Fin.castAdd t y) v b
  have h0 (b : I) : 0 ≤ D b :=
    sum_nonneg fun v _ => ite_nonneg le_rfl (hp.nonneg _ _ _ _)
  have col (b : I) :
      6*(∑ a : I, if c.check x y a b then 0 else blend (readBit u.P f a) (readBit u.P z a) T (Q.P b))
        ≤ 15*D b + 8*size (X * Q.P b)^2 := by
    refine cost_column (P:=u.P f.index) (T:=T) e (Q.P b)
      (fun a => c.check x y a b) ?_ (h0 b) ?_ (u.P z.index)
    · intro a a' ha ha'
      rw [← q]
      exact reject_sign r b a a' ha ha'
    · exact fun a ha => hit_paid hp hr r ha h q
  have sum := sum_le_sum (s:=univ) fun b _ => col b
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Energy.cols Q X] at sum
  have origin : (∑ b, D b) ≤ charge (s.board c) p (Fin.castAdd t y) := by
    unfold D
    rw [sum_comm]
    apply charge_le hp
    exact s.known c f.index y (sampled_of_bad h.1 (pin_bad r bad h q (v:=a) rfl))
  have sep : Fin.castAdd t y ≠ Fin.natAdd m i := by
    intro eq
    have e' := congrArg Fin.val eq
    simp only [Fin.val_castAdd,Fin.val_natAdd] at e'
    omega
  have both : charge (s.board c) p (Fin.castAdd t y) + charge (s.board c) p (Fin.natAdd m i)
      ≤ bill (s.board c) p := pair_le sep _ (charge_nonneg _ hp)
  change size X^2 ≤ _ at w
  unfold loss
  rw [sum_comm]
  unfold Q at sum
  linarith only [sum,w,both,origin,charge_nonneg (s.board c) hp (Fin.castAdd t y)]

theorem paid_row (g : s.Valid c) (hp : p.IsProb) (hr : Realizes u p) (i : Fin t) (y : Fin m) :
    let r := s.moved i
    3*loss u.P r.first r.last T (u.Q (Fin.castAdd t y)) (c.check r.old y)
      ≤ 8*bill (s.board c) p := by
  dsimp only
  obtain ⟨r,e,f,z,touched⟩ := g.rows i
  by_cases bad : ∃ a b, c.check (s.moved i).old y a b = false
  · obtain ⟨a,b,w⟩ := bad
    have h := pin_cost hp hr i
    rcases touched _ _ (active r w) with q|q
    · exact paid_face hp hr r w f q e i h
    · rw [loss_comm]
      apply paid_face hp hr r w z q e.symm i
      rw [← size_neg]
      simpa only [comm,delta,neg_sub] using h
  · push Not at bad
    have yes (a b : I) : c.check (s.moved i).old y a b = true := by
      cases w : c.check (s.moved i).old y a b <;> simp_all
    simp only [loss,yes,if_true,sum_const_zero,mul_zero]
    exact mul_nonneg (by norm_num) (bill_nonneg _ hp)

#print axioms paid_face
#print axioms paid_row
end
end MIPStar.Connes.Phase3Weft
