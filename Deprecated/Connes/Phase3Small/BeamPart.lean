import Deprecated.Connes.Phase3Small.BeamOld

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
    (h : s.Valid w (u.board c)) (ready : Checked (w:=w) r s u c)
    (valid : u.Valid c)

include h
theorem mirror (i : Fin t) (f : Face l) (e : f = (u.moved i).first ∨ f = (u.moved i).last)
    (a : I) (v : Reliable (w:=w) r s u c i f) :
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
theorem turn (i : Fin t) (a : I) :
    let z := u.moved i
    Square.Close ((bothPins (w:=w) r s u i : ℝ)/10*δ) (readBit (alice D) z.last a * readBit (alice D) z.first a * T)
      (readBit (alice D) z.first a * readBit (alice D) z.last a * T) := by
  obtain ⟨v,z⟩ := ready.2 i
  have p := mirror D h i _ (.inl rfl) a v
  have q := mirror D h i _ (.inr rfl) a z
  apply (change_order p q).mono
  unfold bothPins
  exact le_of_eq (by push_cast; ring)

theorem transfer (x : Fin n) (y : Fin m) (a : I) (g : Bits)
    (bad : ∀ j, g j = true → c.check x y a j = false) {j : I} (e : g j = true)
    (o : c.row x = none) {f : Face l} (p : f.Match c x (u.origin f.index))
    (q : c.color y = f.axis) {i : Fin t} (v : Reliable (w:=w) r s u c i f) :
    size (readBit (alice D) f a*T*(bob D (Fin.castAdd t y)).pick g) ≤ (hit (w:=w) r s f y : ℝ)/10*δ := by
  have z := sampled_of_bad p.1 (pin_bad o (bad j e) p q (v:=a) rfl)
  have z' := u.known c _ y z
  have e' : Allow (w:=w) r s u i f y := of_decide_eq_true (List.all_eq_true.mp v.2 y z)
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

theorem bundle {x : Fin n} {y : Fin m} (o : c.row x = none) {f : Face l}
    (p : f.Match c x (u.origin f.index)) (q : c.color y = f.axis)
    {i : Fin t} (v : Reliable (w:=w) r s u c i f) (b : Bool) :
    size (part (alice D f.index) f.axis b*T*
      (bob D (Fin.castAdd t y)).pick (mask (c.check x y) f.axis b))^2 ≤ ((hit (w:=w) r s f y : ℝ)/10*δ)^2 := by
  let g := mask (c.check x y) f.axis b
  by_cases ex : ∃ j, g j = true
  · obtain ⟨j,e⟩ := ex
    obtain ⟨a,ha,_⟩ := of_decide_eq_true e
    have g' (i : I) (u' : g i = true) : c.check x y a i = false := by
      obtain ⟨z,hz,e'⟩ := of_decide_eq_true u'
      exact same o e' (by rw [q]; exact ha.trans hz.symm)
    have t := transfer D h x y a g g' e o p q v
    unfold readBit at t
    change sign a f.axis = b at ha
    rw [ha] at t
    exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) t 2
  · have ef : ∀ j, mask (c.check x y) f.axis b j = false :=
      fun j => Bool.eq_false_iff.mpr (fun h' => ex ⟨j,h'⟩)
    simp only [Obs.pick,Obs.eval,ef,bit,Bool.false_eq_true,if_false,zero_smul,sum_const_zero,
      Matrix.mul_zero,size,rectHSNorm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact sq_nonneg _

#print axioms bundle
#print axioms turn
end
end MIPStar.Connes.Phase3Small.Beam.Read
