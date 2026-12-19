import Connes.Phase3Wing.GlazeTransfer

/-! For a binary label on Alice's answer, retain the combined energy
of the two corresponding rejection events on Bob's side. -/
namespace MIPStar.Connes.Phase3Wing.Glaze
open Square Matrix AltPort Finset Phase3Small
open Double (Test Slot)
open Mux (Meter)
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test} {r : w.p.Centers}

theorem meter_eq {p q : Meter Bool d} (h : ∀ a, p.P a = q.P a) : p = q := by
  cases p
  cases q
  congr 1
  exact funext h

theorem post_pull (p : Meter I d) (u : U d) (f : Bits) :
    (Nine.pull p u).post f = Nine.pull (p.post f) u :=
  meter_eq (read_pull p u f)

theorem post_twice {α : Type} [Fintype α] (p : Meter α d) (f : α → I) (g : Bits) :
    (p.post f).post g = p.post (g ∘ f) :=
  meter_eq (twice p f g)

def cost (r : w.p.Centers) (u v : Slot) : ℕ :=
  10*Beam.charge (w:=w) u v + 29*(Beam.radius (w:=w) r u v + 37)

def Joint (D : Beam.Rates (w:=w) r c T δ) : Prop :=
  ∀ u v, w.usable u v → ∀ (f : Bits) (g : Bool → Bits),
    (∀ i j, g (f i) j = true → c u v i j = false) →
    size (band ((D.a u).post f) ((D.b v).post (g true)) ((D.b v).post (g false)) T) ≤
      (cost (w:=w) r u v:ℝ)/10*δ

variable {s : Aligned w.p c T (88*δ)} (p : Beam.Profile s) (hd : 0 ≤ δ)
  (t : Mask.Deep w s) (r : w.p.Centers) (paths : w.Paths r) (h : Beam.Fits r)
  (l : Orbit.Transfer (Beam.inner p hd r h))
include hd t

theorem local_bound (u v : Slot) (e : w.usable u v)
    (N : ℕ) (pair : Square.Close (((N : ℝ)-88)*δ)
      (((s.square r).p (w.p.w.row u.1)).P u.2 * T * ((s.square r).q (w.p.w.col v.1)).P v.2)
      ((report (s.p u.1) (w.left u.1)).P (w.left u.1 u.2) *
        T * (report (s.q v.1) (w.right v.1)).P (w.right v.1 v.2)))
    (f : Bits) (g : Bool → Bits) (bad : ∀ i j, g (f i) j = true → c u v i j = false) :
    size (band ((s.p u.1).post (f ∘ Prod.snd)) ((s.q v.1).post (g true ∘ Prod.snd))
      ((s.q v.1).post (g false ∘ Prod.snd))
      (((s.square r).p (w.p.w.row u.1)).P u.2 * T * ((s.square r).q (w.p.w.col v.1)).P v.2)) ≤
      ((N:ℝ)+37)*δ := by
  apply le_trans (shift _ _ _ pair).bound
  let U := (report (s.p u.1) (w.left u.1)).P (w.left u.1 u.2) *
    T * (report (s.q v.1) (w.right v.1)).P (w.right v.1 v.2)
  let P := (s.p u.1).post (f ∘ Prod.snd)
  let Q := fun b => (s.q v.1).post (g b ∘ Prod.snd)
  have hit (b : Bool) : size (P.P b*U*(Q b).P true) ≤ 88*δ := by
    apply Mask.raw t u v e f (g b) b true
    intro i j hi hj
    exact bad i j (by rw [hi,hj])
  have a : size (band P (Q true) (Q false) U) ≤ 125*δ := by
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity : 0 ≤ 125*δ)).mp
    rw [band_sq]
    have z (b : Bool) := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (hit b) 2
    linarith only [z true,z false,sq_nonneg δ]
  exact (add_le_add a le_rfl).trans (by linarith)

theorem joint_at (eff : Beam.Efficient l) (u v : Slot) (e : w.usable u v)
    (N : ℕ) (pair : Square.Close (((N : ℝ)-88)*δ)
      (((s.square r).p (w.p.w.row u.1)).P u.2 * T * ((s.square r).q (w.p.w.col v.1)).P v.2)
      ((report (s.p u.1) (w.left u.1)).P (w.left u.1 u.2) *
        T * (report (s.q v.1) (w.right v.1)).P (w.right v.1 v.2)))
    (f : Bits) (g : Bool → Bits) (bad : ∀ i j, g (f i) j = true → c u v i j = false) :
    let a := l.left (Beam.row (w.p.w.row u.1),u.2) ((s.p u.1).post Prod.snd)
    let b := l.right (w.p.w.col v.1,Beam.labels (w.p.w.col v.1) v.2) ((s.q v.1).post Prod.snd)
    size (band (a.post f) (b.post (g true)) (b.post (g false)) l.state) ≤
      ((10*Beam.charge (w:=w) u v + 29*(N+37):ℕ):ℝ)/10*δ := by
  simp only [Orbit.Transfer.left,Orbit.Transfer.right,post_pull]
  have z := Beam.scale_ok (w:=w) u v hd
  apply le_trans _ (show Beam.scale (w:=w) u v δ +
      57/20*(((N:ℝ)+37)*δ) ≤ ((10*Beam.charge (w:=w) u v + 29*(N+37):ℕ):ℝ)/10*δ by
    push_cast
    linarith only [z,hd,mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) hd])
  apply relay eff _ _ _ _ _ (Beam.cross e.1.2) (by positivity)
  rw [post_twice,post_twice,post_twice,Beam.rectangle]
  exact local_bound hd t r u v e N pair f g bad

theorem joint (eff : Beam.Efficient l) : Joint (Beam.deliver p hd t r paths h l eff) := by
  intro u v e f g bad
  exact joint_at p hd t r h l eff u v e _ (Beam.exact_pair p hd t r paths h u v e) f g bad

#print axioms joint
end
end MIPStar.Connes.Phase3Wing.Glaze
