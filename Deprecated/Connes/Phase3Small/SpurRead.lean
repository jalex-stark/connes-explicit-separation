import Deprecated.Connes.Phase3Small.BeamRead

/-! A transferred comparison only uses a representative at columns
of its matched axis. In particular, a copy needed on another axis
does not have to be charged to this transfer. -/
namespace MIPStar.Connes.Phase3Small.Beam
open Square Matrix Finset Weft
open Mux (Meter)
variable {n m l t d k : ℕ} {w : Mask} (r : w.p.Centers) (s : Relay l (m+t))
    (u : Layout n l t) (c : Board n m)

def Selected (i : Fin t) (f : Face l) : Prop :=
  s.p.pass f.index (Fin.natAdd m i) = s.p.x f.index ∧
  (c.choices (u.origin f.index)).all (fun y => decide (c.color y = f.axis → Allow (w:=w) r s u i f y)) = true

instance (i : Fin t) (f : Face l) : Decidable (Selected (w:=w) r s u c i f) := by
  unfold Selected; infer_instance

def Supports : Prop := (∀ x, (c.choices (u.origin x)).all (fun y =>
    decide (Cheap (w:=w) r s x (Fin.castAdd t y))) = true) ∧
  ∀ i, Selected (w:=w) r s u c i (u.moved i).first ∧ Selected (w:=w) r s u c i (u.moved i).last

instance : Decidable (Supports (w:=w) r s u c) := by unfold Supports; infer_instance

end MIPStar.Connes.Phase3Small.Beam

namespace MIPStar.Connes.Phase3Small.Beam.Read
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true same group zero)
open Tide (plain pick part_tag part_sign direct change_order)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Supports (w:=w) r s u c)
    (valid : u.Valid c)

include h
theorem mirror_axis (i : Fin t) (f : Face l) (e : f = (u.moved i).first ∨ f = (u.moved i).last)
    (a : I) (v : Selected (w:=w) r s u c i f) :
    Square.Close ((pin (w:=w) r s i f : ℝ)/10*δ) (readBit (alice D) f a*T)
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
    Square.Close ((bothPins (w:=w) r s u i : ℝ)/10*δ) (readBit (alice D) z.last a * readBit (alice D) z.first a * T)
      (readBit (alice D) z.first a * readBit (alice D) z.last a * T) := by
  obtain ⟨v,z⟩ := ready.2 i
  have p := mirror_axis D h i _ (.inl rfl) a v
  have q := mirror_axis D h i _ (.inr rfl) a z
  apply (change_order p q).mono
  unfold bothPins
  exact le_of_eq (by push_cast; ring)

theorem transfer_axis (x : Fin n) (y : Fin m) (a : I) (g : Bits)
    (bad : ∀ j, g j = true → c.check x y a j = false) {j : I} (e : g j = true)
    (o : c.row x = none) {f : Face l} (p : f.Match c x (u.origin f.index))
    (q : c.color y = f.axis) {i : Fin t} (v : Selected (w:=w) r s u c i f) :
    size (readBit (alice D) f a*T*(bob D (Fin.castAdd t y)).pick g) ≤ (hit (w:=w) r s f y : ℝ)/10*δ := by
  have z := sampled_of_bad p.1 (pin_bad o (bad j e) p q (v:=a) rfl)
  have z' := u.known c _ y z
  have e' : Allow (w:=w) r s u i f y := (of_decide_eq_true (List.all_eq_true.mp v.2 y z)) q
  obtain ⟨d',a'⟩ := direct h _ _ z' e'.1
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
    {i : Fin t} (v : Selected (w:=w) r s u c i f) (b : Bool) :
    size (part (alice D f.index) f.axis b*T*
      (bob D (Fin.castAdd t y)).pick (mask (c.check x y) f.axis b))^2 ≤ ((hit (w:=w) r s f y : ℝ)/10*δ)^2 := by
  let g := mask (c.check x y) f.axis b
  by_cases ex : ∃ j, g j = true
  · obtain ⟨j,e⟩ := ex
    obtain ⟨a,ha,_⟩ := of_decide_eq_true e
    have g' (i : I) (u' : g i = true) : c.check x y a i = false := by
      obtain ⟨z,hz,e'⟩ := of_decide_eq_true u'
      exact same o e' (by rw [q]; exact ha.trans hz.symm)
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
#print axioms turn_axis
end
end MIPStar.Connes.Phase3Small.Beam.Read

namespace MIPStar.Connes.Phase3Small.Beam.Read
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true same group zero)
open Tide (plain pick part_tag part_sign direct change_order)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Supports (w:=w) r s u c)
    (valid : u.Valid c)

open Phase3Weft
include h
theorem face_axis {x : Fin n} (y : Fin m) (o : c.row x = none) {f z : Face l}
    (p : f.Match c x (u.origin f.index)) (q : c.color y = f.axis)
    {i : Fin t} (v : Selected (w:=w) r s u c i f)
    {a b : I} (bad : c.check x y a b = false) (e : f.axis ≠ z.axis)
    (w' : size (comm (alice D f.index) (alice D z.index) f.axis z.axis T)^2 ≤ ((bothPins (w:=w) r s u i : ℝ)/10*δ)^2) :
    loss (alice D) f z T (bob D (Fin.castAdd t y)) (c.check x y) ≤ (59000*δ)^2 := by
  have known := sampled_of_bad p.1 (pin_bad o bad p q (v:=a) rfl)
  have t : Allow (w:=w) r s u i f y := (of_decide_eq_true (List.all_eq_true.mp v.2 y known)) q
  have k : 30 * (hit (w:=w) r s f y : ℝ)^2 +
      8 * (bothPins (w:=w) r s u i : ℝ)^2 ≤ 6*590000^2 := by exact_mod_cast t.2
  refine side _ e ?_ (bundle_axis D h o p q v) ?_ w'
  · intro b a a' h₁ h₂
    rw [← q]
    exact Phase3Weft.reject_sign o _ _ _ h₁ h₂
  · linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg δ)]

include ready valid
theorem moved_axis (i : Fin t) (y : Fin m) :
    let z := u.moved i
    loss (alice D) z.first z.last T (bob D (Fin.castAdd t y)) (c.check z.old y) ≤ (59000*δ)^2 := by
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
end MIPStar.Connes.Phase3Small.Beam.Read

namespace MIPStar.Connes.Phase3Small.Beam.Read
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true same group zero)
open Tide (plain pick part_tag part_sign direct change_order)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Supports (w:=w) r s u c)
    (valid : u.Valid c)

open Phase3Weft
include h ready valid
theorem price_axis (x : Fin l ⊕ Fin t) (y : Fin m) (v : y ∈ c.choices (u.source x)) :
    (∑ a, ∑ b, if c.check (u.source x) y a b then 0 else
      entry u (alice D) x a T (((bob D) (Fin.castAdd t y)).P b))
        ≤ (59000*δ)^2 := by
  cases x with
  | inr i => exact moved_axis D h ready valid i y
  | inl x =>
    refine le_trans ?_ (unchanged D h x _ (u.known c _ y v) (of_decide_eq_true (List.all_eq_true.mp (ready.1 x) y v)))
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
    ∃ (D' K : ℕ) (Y : Rect D' K), size Y = 1 ∧ Nonempty (Attempt c Y (118000*δ)) := by
  let q := unrestricted (u.board c) (alice D) (bob D) T
  obtain ⟨d',k',_,_,Y,P,Q,e,hp,hq,hr⟩ := Dilate.rectangular (balanced valid q ht)
  have pos := D.nonneg
  refine ⟨d',k',Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y hxy a b mask _ good
  rw [show 118000*δ/2 = 59000*δ by ring]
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
end MIPStar.Connes.Phase3Small.Beam.Read
