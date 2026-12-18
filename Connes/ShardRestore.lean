module

public import Connes.ShardAgree

@[expose] public section
/-! SHARD §2. Pull a rejected pair back to its full four-valued
measurement by restoring only the relevant class of outcomes. -/
namespace MIPStar.Connes.Shard.Sheet
open Square Double Matrix
open Mux (Meter)
noncomputable section
variable {d k n m : ℕ} {T : Rect d k} {δ : ℝ} {w : Roles}
    {c : Weft.Play n m} {s : Sheet n m}

theorem unchanged {x : Fin n} {y : Fin m} {u : Slot} (e : s.part u = none) :
    s.safe c x y u := by
  intro a b i t
  simp only [read,e,clip] at t
  rw [t]

variable (D : Delivered w (s.board c) T δ) (h : s.Valid w c)
include D h

theorem close (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a : I) :
    let u := s.p.pass x y
    let f := s.read u
    Square.Close (4*δ) (((D.p (s.p.x x)).post f).P a*T) (((D.p u).post f).P a*T) := by
  obtain ⟨z,_,v|⟨l,k,g,_⟩⟩ := h.all x y e
  · dsimp only
    rw [v]
    exact (Square.Close.refl _).mono (by linarith only [D.pos])
  have l' := agree D l _ _ (read_main h g z) a
  have k' := agree D k _ _ (read_copy g) a
  exact (l'.trans k'.symm).mono (by linarith)

theorem lost (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a b : I)
    (bad : c.check x y a b = false) :
    let u := s.p.pass x y
    let f := s.read u
    size (((D.p u).post f).P (f a)*T*((D.q (s.p.y y)).post id).P b) ≤ δ := by
  obtain ⟨z,k,g⟩ := h.all x y e
  have v : s.safe c x y (s.p.pass x y) := by
    rcases g with t|⟨_,_,_,t|t⟩
    · rw [t]
      exact unchanged (h.first x).2
    · exact unchanged t
    · exact t
  apply D.hit _ _ k
  intro i j hi hj
  change j = b at hj
  rw [board,decide_eq_false_iff_not]
  rintro ⟨l,t,w⟩
  simp only [Double.Plan.board,z,h.last,Double.Plan.verify,Sum.elim_inl,hj,
    v a b l (t.trans hi),bad] at w
  exact Bool.false_ne_true w

theorem recover (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a b : I)
    (bad : c.check x y a b = false) :
    size ((D.p (s.p.x x)).P a*T*((D.q (s.p.y y)).post id).P b) ≤ 5*δ := by
  let f := s.read (s.p.pass x y)
  let v := (D.p (s.p.x x))
  have t := (close D h x y e (f a)).rproj (((D.q (s.p.y y)).post id).proj b)
  have u := t.bound
  have l := lost D h x y e a b bad
  have top : size ((v.post f).P (f a)*T*((D.q (s.p.y y)).post id).P b) ≤ 5*δ :=
    u.trans (by dsimp only at l; linarith only [l])
  have r : Square.Close (5*δ) ((v.post f).P (f a)*T*((D.q (s.p.y y)).post id).P b) 0 :=
    by rwa [Square.Close,sub_zero]
  have q := r.lproj (v.proj a)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_zero,Square.Close,sub_zero] at q
  change size (v.P a * v.bunch f (f a) * _ * _) ≤ _ at q
  rw [Meter.mul_bunch,ite_eq_left rfl] at q
  exact q

#print axioms recover
end
end MIPStar.Connes.Shard.Sheet
