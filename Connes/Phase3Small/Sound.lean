import Connes.Phase3Small.Delivery

/-! The row-copy proof from Shard needs the routed pairs and the
two shared-column comparisons only. Strengthen those hypotheses to
require unique completion and keep the original error budget. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Double (Test Slot marks yes no)
open Shard (Sheet)
open Mux (Meter)
variable {n m : ℕ} (s : Sheet n m) (w : Frame) (c : Weft.Play n m)

def covers (x : Fin n) (y : Fin m) : Prop :=
  let u := s.p.pass x y
  s.p.left u = some x ∧ w.usable u (s.p.y y) ∧
    (u = s.p.x x ∨
      (w.usable (s.p.x x) (s.tag u) ∧ w.usable u (s.tag u) ∧
        s.sees c u ∧ (s.part u = none ∨ s.safe c x y u)))

instance (x : Fin n) (y : Fin m) : Decidable (covers s w c x y) := by
  unfold covers
  dsimp only
  infer_instance

structure Valid : Prop where
  first : ∀ x, s.p.left (s.p.x x) = some x ∧ s.part (s.p.x x) = none
  last : ∀ y, s.p.right (s.p.y y) = some (.inl y)
  all : ∀ x, ∀ y ∈ c.choices x, covers s w c x y

theorem validate
    (x : ∀ i, s.p.left (s.p.x i) = some i ∧ s.part (s.p.x i) = none)
    (y : ∀ j, s.p.right (s.p.y j) = some (.inl j))
    (h : ∀ i, (c.choices i).all (fun j => decide (covers s w c i j)) = true) :
    Valid s w c :=
  ⟨x,y,fun i j hj => of_decide_eq_true ((List.all_eq_true.mp (h i)) j hj)⟩

#print axioms validate
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Frame}
    {c : Weft.Play n m} {s : Sheet n m}

theorem agree {test : Test} (D : Delivered w test T δ) {u v : Slot} (h : w.usable u v)
    (f g : I → I) (e : ∀ i j, test u v i j = true → f i = g j) (a : I) :
    Square.Close (2*δ) (((D.a u).post f).P a*T) (T*((D.b v).post g).P a) := by
  have q (b z : Bool) (d : b ≠ z) :
      size (((D.a u).post f |>.post (marks a)).P b * T *
        ((D.b v).post g |>.post (marks a)).P z) ≤ δ := by
    rw [Nine.twice,Nine.twice]
    apply D.hit _ _ h
    intro i j hi hj
    apply Bool.eq_false_iff.mpr
    intro w
    exact d (hi.symm.trans ((congrArg (marks a) (e i j w)).trans hj))
  have l := q true false (by decide)
  have r := q false true (by decide)
  rw [yes,no] at l
  rw [no,yes] at r
  have once (t : ℕ) (p : Meter I t) (g : I → I) :
      ((p.post g).post id).P a = (p.post g).P a := by rw [Nine.twice,Function.id_comp]
  rw [once,once] at l r
  exact Nine.two_blocks l r

theorem read_main {u : Slot} {x : Fin n} (h : Valid s w c) (e : s.sees c u) (z : s.p.left u = some x)
    (i j : I) (f : s.board c (s.p.x x) (s.tag u) i j = true) :
    s.read u i = s.bit u j := by
  rw [Sheet.board,decide_eq_true_eq] at f
  obtain ⟨a,t,v⟩ := f
  have l := h.first x
  simp only [Sheet.read,l.2,Shard.clip] at t
  apply e
  rw [Double.Plan.board,z,← l.1]
  rw [Double.Plan.board,t] at v
  exact v

variable (D : Delivered w (s.board c) T δ) (h : Valid s w c)
section
include D h

theorem close (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a : I) :
    let u := s.p.pass x y
    let f := s.read u
    Square.Close (4*δ) (((D.a (s.p.x x)).post f).P a*T) (((D.a u).post f).P a*T) := by
  obtain ⟨z,_,v|⟨l,k,g,_⟩⟩ := h.all x y e
  · dsimp only
    rw [v]
    exact (Square.Close.refl _).mono (by linarith only [D.pos])
  have l' := agree D l _ _ (read_main h g z) a
  have k' := agree D k _ _ (Sheet.read_copy g) a
  exact (l'.trans k'.symm).mono (by linarith)

theorem lost (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a b : I)
    (bad : c.check x y a b = false) :
    let u := s.p.pass x y
    let f := s.read u
    size (((D.a u).post f).P (f a)*T*((D.b (s.p.y y)).post id).P b) ≤ δ := by
  obtain ⟨z,k,g⟩ := h.all x y e
  have v : s.safe c x y (s.p.pass x y) := by
    rcases g with t|⟨_,_,_,t|t⟩
    · rw [t]
      exact Sheet.unchanged (h.first x).2
    · exact Sheet.unchanged t
    · exact t
  apply D.hit _ _ k
  intro i j hi hj
  change j = b at hj
  rw [Sheet.board,decide_eq_false_iff_not]
  rintro ⟨l,t,w⟩
  simp only [Double.Plan.board,z,h.last,Double.Plan.verify,Sum.elim_inl,hj,
    v a b l (t.trans hi),bad] at w
  exact Bool.false_ne_true w

theorem recover (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a b : I)
    (bad : c.check x y a b = false) :
    size ((D.a (s.p.x x)).P a*T*((D.b (s.p.y y)).post id).P b) ≤ 5*δ := by
  let f := s.read (s.p.pass x y)
  let v := (D.a (s.p.x x))
  have t := (close D h x y e (f a)).rproj (((D.b (s.p.y y)).post id).proj b)
  have u := t.bound
  have l := lost D h x y e a b bad
  have top : size ((v.post f).P (f a)*T*((D.b (s.p.y y)).post id).P b) ≤ 5*δ :=
    u.trans (by dsimp only at l; linarith only [l])
  have r : Square.Close (5*δ) ((v.post f).P (f a)*T*((D.b (s.p.y y)).post id).P b) 0 :=
    by rwa [Square.Close,sub_zero]
  have q := r.lproj (v.proj a)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_zero,Square.Close,sub_zero] at q
  change size (v.P a * v.bunch f (f a) * _ * _) ≤ _ at q
  rw [Meter.mul_bunch,if_pos rfl] at q
  exact q

end
#print axioms recover
open Crown
open Double (Readout bits budget lift_exists)
open Frame (played)

def trial (D : Delivered w (s.board c) T δ) (h : Valid s w c) :
    Weft.Trial c T (160*δ) where
  P x :=
    let v := D.a (s.p.x x)
    ⟨v.P,v.ok.adj,v.ok.idem,v.ok.orth,v.ok.total⟩
  Q y := (D.b (s.p.y y)).obs id
  pos := mul_nonneg (by norm_num) D.pos
  test x y t a b z := by
    have u := recover D h x y t a b z
    exact (mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ 32 by norm_num)).trans (by linarith)

theorem extract (v : Raw w (s.board c) T (tiny (Double.budget r b))) (ht : size T = 1)
    (z : w.Centers) (a : Valid s w c) (f : Weft.Forces c b) : Witness (tiny r) := by
  have h : 2^40 * tiny (Double.budget r b) ≤ tiny (r+(b+13)) := tiny_mul (by unfold Double.budget; omega)
  have q := h.trans (tiny_one _)
  obtain ⟨u⟩ := lift_exists v.magic ht (by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans q)
  let y := v.middle u
  obtain ⟨l⟩ := lift_exists (y.magic z) u.norm (by
    simp only [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans q)
  apply f (trial (y.inside z l) a) l.norm
  simp only [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans h

variable {l t : ℕ} [NeZero l] [NeZero t]

theorem sound (z : w.Centers) (a : Valid s w c) (x : Readout l) (y : Readout t)
    (f : Weft.Forces c b) (h : ¬ Witness (tiny r)) :
    (played w (s.board c) x y).qValue ≤ 1 - tiny (bits r b) := by
  apply (played w (s.board c) x y).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : J → Meter (Fin l) d := fun x => ⟨P x,hp x⟩
  let Q' : J → Meter (Fin t) k := fun y => ⟨Q y,hq y⟩
  obtain ⟨v⟩ := decode (T:=T) (P:=P') (Q:=Q') (r:=Double.budget r b) (w:=w)
    (c:=s.board c) (f:=x) (g:=y) S.corr_isProb (sub_le_comm.mp e.le) hr
  exact h (extract v ht z a f)

#print axioms sound
end
end MIPStar.Connes.Phase3Small
