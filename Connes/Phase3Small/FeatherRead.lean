import Connes.Phase3Small.FeatherOld

namespace MIPStar.Connes.Phase3Small.Feather
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true group zero)
open Tide (plain pick part_tag part_sign change_order)
open Beam (Rates hit)
open Beam.Read (alice bob)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {Z : Fin t → Fin m × J} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : LayoutOK (w:=w) s u c) (ready : Ready (w:=w) r s u c Z L)
    (valid : u.Valid c)

include h
theorem transfer_axis (x : Fin n) (y : Fin m) (a : I) (g : Bits)
    (bad : ∀ j, g j = true → c.check x y a j = false) {j : I} (e : g j = true)
    (o : c.row x = none) {f : Face l} (p : f.Match c x (u.origin f.index))
    (q : c.color y = f.axis) {i : Fin t} (v : Selected (w:=w) r s u c Z L i f) :
    size (readBit (alice D) f a*T*(bob D (Fin.castAdd t y)).pick g) ≤ (hit (w:=w) r s f y : ℝ)/10*δ := by
  have z := sampled_of_bad p.1 (pin_bad o (bad j e) p q (v:=a) rfl)
  have e' : Allow (w:=w) r s u Z L i f y := (of_decide_eq_true (List.all_eq_true.mp v y z)) q
  obtain ⟨d',a'⟩ := direct h _ _ z e'.1
  unfold readBit alice bob
  rw [part_sign,Tide.pick]
  apply D.hit _ _ d'
  · intro i b hi hb
    apply Bool.eq_false_iff.mpr
    intro t'
    have b' := a' _ _ t'
    rw [u.compare _ _ y z] at b'
    exact Bool.false_ne_true ((pin_bad o (bad b hb) p q hi).symm.trans b')

theorem bundle_axis {x : Fin n} {y : Fin m} (o : c.row x = none) {f : Face l}
    (p : f.Match c x (u.origin f.index)) (q : c.color y = f.axis)
    {i : Fin t} (v : Selected (w:=w) r s u c Z L i f) (b : Bool) :
    size (part (alice D f.index) f.axis b*T*
      (bob D (Fin.castAdd t y)).pick (mask (c.check x y) f.axis b))^2 ≤ ((hit (w:=w) r s f y : ℝ)/10*δ)^2 := by
  let g := mask (c.check x y) f.axis b
  by_cases ex : ∃ j, g j = true
  · obtain ⟨j,e⟩ := ex
    obtain ⟨a,ha,_⟩ := of_decide_eq_true e
    have g' (i : I) (u' : g i = true) : c.check x y a i = false := by
      obtain ⟨z,hz,e'⟩ := of_decide_eq_true u'
      exact Drift.same o e' (by rw [q]; exact ha.trans hz.symm)
    have t := transfer_axis D h x y a g g' e o p q v
    unfold readBit at t
    change sign a f.axis = b at ha
    rw [ha] at t
    exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) t 2
  · have ef : ∀ j, mask (c.check x y) f.axis b j = false :=
      fun j => Bool.eq_false_iff.mpr (fun h' => ex ⟨j,h'⟩)
    simp only [Obs.pick,Obs.eval,ef,bit,Bool.false_eq_true,if_false,zero_smul,sum_const_zero,
      Matrix.mul_zero,size,rectHSNorm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact sq_nonneg _

#print axioms bundle_axis
end
end MIPStar.Connes.Phase3Small.Feather

namespace MIPStar.Connes.Phase3Small.Feather
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true group zero)
open Tide (plain pick part_tag part_sign change_order)
open Beam (Rates hit)
open Beam.Read (alice bob)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {Z : Fin t → Fin m × J} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : LayoutOK (w:=w) s u c) (ready : Ready (w:=w) r s u c Z L)
    (valid : u.Valid c)

open Phase3Weft
theorem side {H K U : ℝ} {i j : J} {P R : Obs d} {Q : Obs k}
    (V : I → I → Bool) (e : i ≠ j)
    (hs : ∀ b a a', V a b = false → V a' b = false → sign a i = sign a' i)
    (hit : ∀ p, size (part P i p*T*Q.pick (mask V i p))^2 ≤ (H)^2)
    (bill : 30*H^2+8*K^2 ≤ 6*(U)^2)
    (w : size (comm P R i j T)^2 ≤ (K)^2) :
    (∑ a, ∑ b, if V a b then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T (Q.P b)) ≤
      (U)^2 := by
  let X := comm P R i j T
  let A := fun p => part P i p*T*Q.pick (mask V i p)
  let Z := fun b => ∑ p, size (A p*Q.P b)^2
  have hz : (∑ b, Z b) ≤ 2*(H)^2 := by
    unfold Z
    rw [sum_comm]
    simp_rw [← Energy.cols]
    exact (sum_le_sum (s:=univ) fun p _ => hit p).trans (by simp)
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

include h
theorem face_axis {x : Fin n} (y : Fin m) (o : c.row x = none) {f z : Face l}
    (p : f.Match c x (u.origin f.index)) (q : c.color y = f.axis)
    {i : Fin t} (v : Selected (w:=w) r s u c Z L i f)
    {a b : I} (bad : c.check x y a b = false) (e : f.axis ≠ z.axis)
    (w' : size (comm (alice D f.index) (alice D z.index) f.axis z.axis T)^2 ≤ ((charge (w:=w) r s u Z i : ℝ)/10*δ)^2) :
    loss (alice D) f z T (bob D (Fin.castAdd t y)) (c.check x y) ≤ ((L:ℝ)*δ)^2 := by
  have known := sampled_of_bad p.1 (pin_bad o bad p q (v:=a) rfl)
  have t : Allow (w:=w) r s u Z L i f y := (of_decide_eq_true (List.all_eq_true.mp v y known)) q
  have k : 30 * (hit (w:=w) r s f y : ℝ)^2 +
      8 * (charge (w:=w) r s u Z i : ℝ)^2 ≤ 6*(10*(L : ℝ))^2 := by exact_mod_cast t.2
  refine side _ e ?_ (bundle_axis D h o p q v) ?_ w'
  · intro b a a' h₁ h₂
    rw [← q]
    exact Phase3Weft.reject_sign o _ _ _ h₁ h₂
  · linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg δ)]

include ready valid
theorem moved_axis (i : Fin t) (y : Fin m) :
    let z := u.moved i
    loss (alice D) z.first z.last T (bob D (Fin.castAdd t y)) (c.check z.old y) ≤ ((L:ℝ)*δ)^2 := by
  dsimp only
  obtain ⟨o,e,p,z,touched⟩ := valid.rows i
  by_cases bad : ∃ a b, c.check (u.moved i).old y a b = false
  · obtain ⟨a,b,w⟩ := bad
    have t₁ := comm_price D i (ready.2 i).1
    have t₂ := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) t₁ 2
    rcases touched _ _ (active o w) with q|q
    · exact face_axis D h y o p q (ready.2 i).2.1 w e t₂
    · rw [loss_comm]
      apply face_axis D h y o z q (ready.2 i).2.2 w e.symm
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
end MIPStar.Connes.Phase3Small.Feather

namespace MIPStar.Connes.Phase3Small.Feather
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true group zero)
open Tide (plain pick part_tag part_sign change_order)
open Beam (Rates hit)
open Beam.Read (alice bob)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {Z : Fin t → Fin m × J} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : LayoutOK (w:=w) s u c) (ready : Ready (w:=w) r s u c Z L)
    (valid : u.Valid c)

open Phase3Weft
include h ready valid
theorem price_axis (x : Fin l ⊕ Fin t) (y : Fin m) (v : y ∈ c.choices (u.source x)) :
    (∑ a, ∑ b, if c.check (u.source x) y a b then 0 else
      entry u (alice D) x a T (((bob D) (Fin.castAdd t y)).P b))
        ≤ ((L:ℝ)*δ)^2 := by
  cases x with
  | inr i => exact moved_axis D h ready valid i y
  | inl x =>
    refine le_trans ?_ (unchanged D x _ (of_decide_eq_true (List.all_eq_true.mp (h x) y v)) (of_decide_eq_true (List.all_eq_true.mp (ready.1 x) y v)))
    refine le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
    rw [u.compare c _ _ v]
    simp only [Layout.source, Sum.elim_inl]
    split
    · rfl
    · let Z := size ((D.a (s.p.x x)).P a*T*(D.b (s.p.y (Fin.castAdd t y))).P b)
      change (Z^2+Z^2)/2 = Z^2
      ring

include D in
theorem restore_axis (ht : size T = 1) :
    ∃ (D' K : ℕ) (Y : Rect D' K), size Y = 1 ∧ Nonempty (Attempt c Y (2*(L:ℝ)*δ)) := by
  let q := unrestricted (u.board c) (alice D) (bob D) T
  obtain ⟨d',k',_,_,Y,P,Q,e,hp,hq,hr⟩ := Dilate.rectangular (balanced valid q ht)
  have pos := D.nonneg
  refine ⟨d',k',Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y hxy a b mask _ good
  rw [show 2*(L:ℝ)*δ/2 = (L:ℝ)*δ by ring]
  apply Square.restricted _ (by positivity) a b mask good
  have z := price_axis D h ready valid (u.restore x) y (by rw [valid.covers]; exact hxy)
  rw [valid.covers] at z
  apply le_trans _ z
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  split
  · rfl
  · exact (hr x y i j).trans (balanced_corr valid q ht x y i j)

#print axioms restore_axis
end
end MIPStar.Connes.Phase3Small.Feather
