import Connes.Phase3Small.TiltPaths

/-! A conditional left slot can cost 78 × 88 units. Full reports
retain their previous price. -/
namespace MIPStar.Connes.Phase3Small.Beam.Tilted

open Square Matrix
open Duo (Site)
open Double (Test Slot)
open Mask (same_post)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
    {s : Aligned w.p c T (88*δ)} (q : Profile s) (hd : 0 ≤ δ)
    (t : Mask.Deep w s) (r : w.p.Centers) (z : Tilt.Paths w r) (f : Fits r)

def lprice (u : Slot) :=
  if r.x (w.p.w.row u.1) = u.1 then 0 else
  if Mask.Same (w.left u.1) (w.p.left u.1) u.2 then left r u.1 else 6864

def rprice (v : Slot) :=
  if r.y (w.p.w.col v.1) = v.1 then 0 else
  if Mask.Same (w.right v.1) (w.p.right v.1) v.2 then right r v.1 else 1144

def radius (u v : Slot) := lprice (w:=w) r u + rprice (w:=w) r v + central (w.p.w.row u.1) (w.p.w.col v.1) + 88

include q hd t z f

theorem via_move_left (u : Slot) :
    Square.Close ((lprice (w:=w) r u : ℝ)*δ)
      ((report (s.p (r.x (w.p.w.row u.1))) (w.left u.1)).P (w.left u.1 u.2) * T)
      ((report (s.p u.1) (w.left u.1)).P (w.left u.1 u.2) * T) := by
  unfold lprice
  split
  · rename_i h
    rw [h,Nat.cast_zero,zero_mul]
    exact Square.Close.refl _
  split
  · rename_i h
    unfold report
    rw [same_post _ _ _ _ h,same_post _ _ _ _ h]
    exact from_left q hd r f u.1 u.2
  rename_i refused
  obtain h|⟨v,a,p,b,x⟩ := z.left u.1 u.2
  · exact False.elim (refused h)
  exact (Tilt.compare r t u.1 u.2 v a p b x).mono (by push_cast; linarith)

theorem via_move_right (v : Slot) :
    Square.Close ((rprice (w:=w) r v : ℝ)*δ)
      (T * (report (s.q (r.y (w.p.w.col v.1))) (w.right v.1)).P (w.right v.1 v.2))
      (T * (report (s.q v.1) (w.right v.1)).P (w.right v.1 v.2)) := by
  unfold rprice
  split
  · rename_i h
    rw [h,Nat.cast_zero,zero_mul]
    exact Square.Close.refl _
  split
  · rename_i h
    unfold report
    rw [same_post _ _ _ _ h,same_post _ _ _ _ h]
    exact from_right q hd r f v.1 v.2
  exact (Tilt.rejoin_right t r z v.1 v.2).mono (by push_cast; linarith)

#print axioms via_move_left
#print axioms via_move_right
end

open Square Matrix
open Double (Test Slot bitA bitB)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
    {s : Aligned w.p c T (88*δ)} (q : Profile s) (hd : 0 ≤ δ)
    (t : Mask.Deep w s) (r : w.p.Centers) (z : Tilt.Paths w r) (fit : Fits r)

include q hd t z fit

theorem via_exact_pair (u v : Slot) (h : w.usable u v) :
    Square.Close (((radius (w:=w) r u v : ℝ)-88)*δ)
      (((s.square r).p (w.p.w.row u.1)).P u.2 * T * ((s.square r).q (w.p.w.col v.1)).P v.2)
      ((report (s.p u.1) (w.left u.1)).P (w.left u.1 u.2) *
        T * (report (s.q v.1) (w.right v.1)).P (w.right v.1 v.2)) := by
  let P := (s.p (r.x (w.p.w.row u.1))).post Prod.fst
  let Q := (s.q (r.y (w.p.w.col v.1))).post Prod.fst
  have path := step q hd r fit (w.p.w.row u.1) (w.p.w.col v.1) (bitA (w.p.w.col v.1) u.2)
  have x := both P Q (w.left u.1) (w.right v.1) (bitA (w.p.w.col v.1))
    (bitB (w.p.w.col v.1) (w.p.w.row u.1)) u.2 v.2 h.1.2 h.2 path
  have l := (via_move_left q hd t r z fit u).rproj
    ((report (s.q (r.y (w.p.w.col v.1))) (w.right v.1)).proj (w.right v.1 v.2))
  have k := (via_move_right q hd t r z fit v).lproj
    ((report (s.p u.1) (w.left u.1)).proj (w.left u.1 u.2))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at k
  exact (x.trans (l.trans k)).mono (by unfold radius; push_cast; linarith)

theorem via_local_bound {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot) (h : w.usable u v) (f : I → A) (g : I → B) (a : A) (b : B)
    (bad : ∀ i j, f i = a → g j = b → c u v i j = false) :
    size (((s.p u.1).post (f ∘ Prod.snd)).P a *
      (((s.square r).p (w.p.w.row u.1)).P u.2 * T * ((s.square r).q (w.p.w.col v.1)).P v.2) *
      ((s.q v.1).post (g ∘ Prod.snd)).P b) ≤ (radius (w:=w) r u v : ℝ)*δ := by
  have reach := (((via_exact_pair q hd t r z fit u v h).lproj
    (((s.p u.1).post (f ∘ Prod.snd)).proj a)).rproj
      (((s.q v.1).post (g ∘ Prod.snd)).proj b)).bound
  apply reach.trans
  have m := Mask.raw t u v h f g a b bad
  linarith only [m]

#print axioms via_local_bound
end

open Square Matrix
open Double (Test Slot)

open Wide (lo)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} (r : w.p.Centers)

def matchCost (u v : Slot) : ℕ :=
  10*charge (w:=w) u v + 41*radius (w:=w) r u v

def hitCost (u v : Slot) : ℕ :=
  10*charge (w:=w) u v + 30*radius (w:=w) r u v

theorem agree_ok (u v : Slot) (hd : 0 ≤ δ) :
    scale (w:=w) u v δ + 41/10*((radius (w:=w) r u v : ℝ)*δ) ≤
      (matchCost (w:=w) r u v : ℝ)/10*δ := by
  unfold matchCost
  push_cast
  linarith only [scale_ok (w:=w) u v hd]

theorem hit_ok (u v : Slot) (hd : 0 ≤ δ) :
    scale (w:=w) u v δ + 3*((radius (w:=w) r u v : ℝ)*δ) ≤
      (hitCost (w:=w) r u v : ℝ)/10*δ := by
  unfold hitCost
  push_cast
  linarith only [scale_ok (w:=w) u v hd]

structure Rates (c : Test) (T : Rect d k) (δ : ℝ) where
  a : Slot → Meter I d
  b : Slot → Meter I k
  nonneg : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot), w.usable u v → ∀ (f : I → A) (g : I → B) (a₀ : A) (b₀ : B),
    (∀ i j, f i = a₀ → g j = b₀ → c u v i j = false) →
    size (((a u).post f).P a₀*T*((b v).post g).P b₀) ≤ (hitCost (w:=w) r u v : ℝ)/10*δ
  agrees : ∀ (u v : Slot), w.usable u v → ∀ (f g : I → I),
    (∀ i j, c u v i j = true → f i = g j) → ∀ x : I,
    Square.Close ((matchCost (w:=w) r u v : ℝ)/10*δ) (((a u).post f).P x*T) (T*((b v).post g).P x)

#print axioms agree_ok
#print axioms hit_ok
end
open Square Matrix

open Double (Test Slot marks yes)
open Mux (Meter)
open Nine (read_pull twice)
open Aligned (marks_post)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
  {s : Aligned w.p c T (88*δ)} (p : Profile s) (hd : 0 ≤ δ) (t : Mask.Deep w s) (r : w.p.Centers) (paths : Tilt.Paths w r)
  (h : Fits r) (l : Orbit.Transfer (inner p hd r h))

variable (eff : Efficient l)
include t paths eff

def via_deliver : Rates (w:=w) r c l.state δ where
  a u := l.left (row (w.p.w.row u.1),u.2) ((s.p u.1).post Prod.snd)
  b v := l.right (w.p.w.col v.1,labels (w.p.w.col v.1) v.2) ((s.q v.1).post Prod.snd)
  nonneg := hd
  hit := by
    intro α β _ _ _ _ u v e f g a b z
    rw [Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply le_trans _ (hit_ok (w:=w) r u v hd)
    apply eff.send _ _ (cross e.1.2) _ _ a b (mul_nonneg (Nat.cast_nonneg _) hd)
    rw [twice,twice,rectangle]
    exact via_local_bound p hd t r paths h u v e f g a b z
  agrees := by
    intro u v e f g eq x
    rw [marks_post _ f x,marks_post _ g x,Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply Square.Close.mono _ (agree_ok (w:=w) r u v hd)
    apply eff.priced _ _ _ _ (cross e.1.2) true (mul_nonneg (Nat.cast_nonneg _) hd)
    intro a b n
    rw [twice,twice,rectangle]
    apply via_local_bound p hd t r paths h u v e
    intro i j hi hj
    apply Bool.eq_false_iff.mpr
    intro good
    exact n (hi.symm.trans ((congrArg (marks x) (eq i j good)).trans hj))

#print axioms via_deliver
end

open Tide (Reading positive amp enough scale)
open Square Crown Weft
open Double (Readout Roles Test Plan)
open Mask (played Strong)
open Mux (Meter)
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

def Restores (z : w.p.Centers) (q : Double.Test) (c : Board n m) (a : ℝ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {δ : ℝ}, Rates (w:=w) z q T δ → size T = 1 →
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (a*δ))

theorem via_extract (v : Packet w.p (s.board o) T (amp r a C))
    (t' : Strong w (s.board o) T (amp r a C) v.p v.q)
    (e : energy v.rates ≤ 4 * amp r a C ^ 2) (ht : size T = 1)
    (z : w.p.Centers) (paths : Tilt.Paths w z) (h : Fits z)
    (rest : Restores (w:=w) z (s.board o) c a)
    (read : Reading c C) (hc : 858000 ≤ a*C) : Witness (tiny r) := by
  have q : a*C * amp r a C ≤ 1 := by
    rw [mul_comm a C, mul_assoc,Tide.scale r hc]
    exact tiny_one _
  have p := (mul_le_mul_of_nonneg_right hc (positive r hc)).trans q
  obtain ⟨r₀⟩ := Sector.peak v.rates
  obtain ⟨u,hu⟩ := setup (gauge v r₀) ht (by
    linarith only [p,v.pos,Sector.shift_le v r₀ e])
  let y := first v r₀ e u
  have m' : Profile y := profile v r₀ e u hu
  obtain ⟨j,hj⟩ := setup (inner m' v.pos z h) u.norm (by linarith only [p,v.pos])
  obtain ⟨_,_,_,hn,⟨v'⟩⟩ := rest (via_deliver m' v.pos (deep t' r₀ e u) z paths h j hj) j.norm
  exact read v' hn (Tide.scale r hc).le

variable [NeZero N] [NeZero M]

theorem via_sound_frame (z : w.p.Centers) (paths : Tilt.Paths w z) (u : Fits z)
    (rest : Restores (w:=w) z (s.board o) c a)
    (x : Readout N) (y : Readout M) (read : Reading c C) (hc : 858000 ≤ a*C)
    (hb : 9*(a*C)^2 ≤ (2:ℝ)^b) (h : ¬ Witness (tiny r)) :
    (played w (s.board o) x y).qValue ≤ 1 - tiny (2*r+b) := by
  apply (played w (s.board o) x y).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : J → Meter (Fin N) d := fun x => ⟨P x,hp x⟩
  let Q' : J → Meter (Fin M) k := fun y => ⟨Q y,hq y⟩
  obtain ⟨v,t,w⟩ := Mask.Entry.capture (T:=T) (P:=P') (Q:=Q') (w:=w) (c:=s.board o)
    (f:=x) (g:=y) (positive r hc) S.corr_isProb
    ((mul_le_mul_of_nonneg_left (sub_le_comm.mp e.le) (by norm_num)).trans (enough r hc hb)) hr
  exact h (via_extract v t w ht z paths u rest read hc)

theorem via_code {e : Relay.Code N M} (z : w.p.Centers) (paths : Tilt.Paths w z) (fit : Fits z)
    (rest : Restores (w:=w) z (s.board o) c a)
    (read : Reading c C) (hc : 858000 ≤ a*C)
    (hb : 9*(a*C)^2 ≤ (2:ℝ)^b) (h : ¬ Witness (tiny r))
    (win : (Relay.Code.game w s e o).coValue = 1) :
    Duo.Result (Relay.Code.game w s e o) N M (2*r+b) := by
  have q : (Relay.Code.game w s e o).qValue ≤ 1 - tiny (2*r+b) := by
    change (Relay.Code.game w s e o).toGame.qValue ≤ _
    rw [← (Relay.Code.labels w s e o).q_eq]
    exact via_sound_frame z paths fit rest _ _ read hc hb h
  refine ⟨?_,rfl,rfl,rfl,rfl,Relay.Code.count w s e o,win,q,q.trans_lt
    (sub_lt_self _ (tiny_pos _)),?_⟩
  · by_contra bad
    exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans win)
  · intro D hd g
    obtain ⟨x,y,_⟩ := Binary.necessary D hd g
    exact ⟨x,y⟩

#print axioms via_extract
#print axioms via_code
end
end MIPStar.Connes.Phase3Small.Beam.Tilted
