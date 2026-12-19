import Connes.Phase3Wing.GlazeAlias

namespace MIPStar.Connes.Phase3Wing.Glaze
open Square Matrix Finset Weft AltPort Phase3Small
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true same group zero)
open Tide (plain pick part_tag part_sign direct change_order)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {R : Ticket}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Desk w R (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Checked R s u c)
    (valid : u.Valid c)

include h
theorem mirror_axis (i : Fin t) (f : Face l) (e : f = (u.moved i).first ∨ f = (u.moved i).last)
    (a : I) (v : Selected R s u c i f) :
    Square.Close ((pin R s i f : ℝ)/10*δ) (readBit (alice D) f a*T)
      (T*part (bob D (Fin.natAdd m i)) f.axis (sign a f.axis)) := by
  have z := u.used c f.index i (by rcases e with e|e <;> simp [Layout.uses,e])
  obtain ⟨l,k⟩ := direct h _ _ z v.1
  unfold readBit alice bob
  rw [part_tag,part_tag]
  refine D.agrees _ _ l _ _ ?_ _
  intro x y p
  have q := k _ _ p
  rw [u.sent] at q
  have g : sign x f.axis = sign y f.axis := by
    rcases e with e|e <;> subst f <;> simp [MyRow.test,Face.test] at q <;> tauto
  simp [Tide.enc,g]

include ready in
theorem turn_axis (i : Fin t) (a : I) :
    let z := u.moved i
    Square.Close ((bothPins R s u i : ℝ)/10*δ) (readBit (alice D) z.last a * readBit (alice D) z.first a * T)
      (readBit (alice D) z.first a * readBit (alice D) z.last a * T) := by
  obtain ⟨v,z⟩ := ready.2 i
  have p := mirror_axis D h i _ (.inl rfl) a v
  have q := mirror_axis D h i _ (.inr rfl) a z
  apply (change_order p q).mono
  unfold bothPins
  exact le_of_eq (by push_cast; ring)

open Phase3Weft
omit h in
theorem side {H K : ℝ} {i j : J} {P R : Obs d} {Q : Obs k}
    (V : I → I → Bool) (e : i ≠ j)
    (hs : ∀ b a a', V a b = false → V a' b = false → sign a i = sign a' i)
    (hit : (∑ p, size (part P i p*T*Q.pick (mask V i p))^2) ≤ (H)^2)
    (bill : 15*H^2+8*K^2 ≤ 6*(51000*δ)^2)
    (w : size (comm P R i j T)^2 ≤ (K)^2) :
    (∑ a, ∑ b, if V a b then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T (Q.P b)) ≤
      (51000*δ)^2 := by
  let X := comm P R i j T
  let A := fun p => part P i p*T*Q.pick (mask V i p)
  let Z := fun b => ∑ p, size (A p*Q.P b)^2
  have hz : (∑ b, Z b) ≤ (H)^2 := by
    unfold Z
    rw [sum_comm]
    simp_rw [← Energy.cols]
    exact hit
  have col (b : I) :
      6*(∑ a, if V a b then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T (Q.P b))
        ≤ 15*Z b + 8*size (X * Q.P b)^2 := by
    refine cost_column (P:=P) (T:=T) e (Q.P b) (fun a => V a b) (hs b)
      (sum_nonneg fun p _ => sq_nonneg _) ?_ R
    intro a ha
    refine le_trans ?_ (single_le_sum (f:=fun p => size (A p*Q.P b)^2)
      (fun _ _ => sq_nonneg _) (mem_univ (sign a i)))
    unfold A
    dsimp only
    rw [Matrix.mul_assoc _ (Q.pick _),Obs.pick,Q.at_right,mask_true V i ha]
    simp [bit]
  have total := sum_le_sum (s:=univ) fun b _ => col b
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Energy.cols Q X] at total
  change size X^2 ≤ _ at w
  rw [sum_comm]
  linarith only [total,hz,w,bill]

theorem bundle {x : Fin n} {y : Fin m} (o : c.row x = none) {f : Face l}
    (p : f.Match c x (u.origin f.index)) (q : c.color y = f.axis)
    (known : y ∈ c.choices (u.origin f.index))
    (same : s.p.pass f.index (Fin.castAdd t y) = s.p.x f.index) :
    (∑ b, size (part (alice D f.index) f.axis b*T*
      (bob D (Fin.castAdd t y)).pick (mask (c.check x y) f.axis b))^2) ≤
        ((hit (t:=t) R s f y : ℝ)/10*δ)^2 := by
  obtain ⟨d',a'⟩ := direct h _ _ (u.known c _ _ known) same
  let f' := fun i => sign i f.axis
  let g := mask (c.check x y) f.axis
  have z := D.joint _ _ d' f' g (by
    intro i j hj
    obtain ⟨a,ha,e⟩ := of_decide_eq_true hj
    apply Bool.eq_false_iff.mpr
    intro t'
    have b' := a' _ _ t'
    rw [u.compare _ _ y known] at b'
    exact Bool.false_ne_true ((pin_bad o e p q ha.symm).symm.trans b'))
  have z' := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) z 2
  rw [band_sq] at z'
  rw [Fintype.sum_bool]
  unfold alice bob
  simp only [part_sign,Tide.pick]
  exact z'

theorem face_axis {x : Fin n} (y : Fin m) (o : c.row x = none) {f z : Face l}
    (p : f.Match c x (u.origin f.index)) (q : c.color y = f.axis)
    {i : Fin t} (v : Selected R s u c i f)
    {a b : I} (bad : c.check x y a b = false) (e : f.axis ≠ z.axis)
    (w' : size (comm (alice D f.index) (alice D z.index) f.axis z.axis T)^2 ≤ ((bothPins R s u i : ℝ)/10*δ)^2) :
    loss (alice D) f z T (bob D (Fin.castAdd t y)) (c.check x y) ≤ (51000*δ)^2 := by
  have known := sampled_of_bad p.1 (pin_bad o bad p q (v:=a) rfl)
  have paid : Allow R s u i f y := (of_decide_eq_true (List.all_eq_true.mp v.2 y known)) q
  have k : 15 * (hit (t:=t) R s f y : ℝ)^2 +
      8 * (bothPins R s u i : ℝ)^2 ≤ 6*510000^2 := by exact_mod_cast paid.2
  refine side _ e ?_ (bundle D h o p q known paid.1) ?_ w'
  · intro b a a' h₁ h₂
    rw [← q]
    exact Phase3Weft.reject_sign o _ _ _ h₁ h₂
  · linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg δ)]

include ready valid
theorem moved_axis (i : Fin t) (y : Fin m) :
    let z := u.moved i
    loss (alice D) z.first z.last T (bob D (Fin.castAdd t y)) (c.check z.old y) ≤ (51000*δ)^2 := by
  dsimp only
  obtain ⟨o,e,p,z,touched⟩ := valid.rows i
  by_cases bad : ∃ a b, c.check (u.moved i).old y a b = false
  · obtain ⟨a,b,w⟩ := bad
    have t₁ := turn_axis D h ready i a
    change size (delta (part _ _ _) (part _ _ _) T) ≤ _ at t₁
    rw [same_left,same_right] at t₁
    have t₂ := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) t₁ 2
    rcases touched _ _ (active o w) with q|q
    · exact face_axis D h y o p q (ready.2 i).1 w e t₂
    · rw [loss_comm]
      apply face_axis D h y o z q (ready.2 i).2 w e.symm
      rw [← size_neg]
      simpa only [Phase3Weft.comm,delta,neg_sub,size] using t₂
  · have yes (a b : I) : c.check (u.moved i).old y a b = true :=
      by cases e' : c.check (u.moved i).old y a b with
         | true => rfl
         | false => exact False.elim (bad ⟨a,b,e'⟩)
    simp only [loss,yes,if_true,sum_const_zero]
    exact sq_nonneg _

#print axioms moved_axis
end
end MIPStar.Connes.Phase3Wing.Glaze
