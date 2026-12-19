import Connes.Phase3Small.BranchRates

namespace MIPStar.Connes.Phase3Small.Mask
open Square Matrix
open Double (Test Slot marks yes no)
open Shard (Sheet)
open Mux (Meter)
variable {n m : ℕ} (s : Sheet n m) (w : Mask) (c : Weft.Play n m)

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
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask}
    {c : Weft.Play n m} {s : Sheet n m}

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

end
end

noncomputable section
namespace Rich
variable {s : Sheet n m} {c : Weft.Play n m}
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {p : Mask}
    (D : Rich p (s.board c) T δ) (h : Valid s p c)
section
include D h

theorem agree (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a : I) :
    let u := s.p.pass x y
    let f := s.read u
    Square.Close (1804*δ) (((D.a (s.p.x x)).post f).P a*T) (((D.a u).post f).P a*T) := by
  obtain ⟨z,_,v|⟨l,k,g,_⟩⟩ := h.all x y e
  · dsimp only
    rw [v]
    exact (Square.Close.refl _).mono (by linarith only [D.nonneg])
  have a₁ := D.agrees _ _ l _ _ (read_main h g z) a
  have a₂ := D.agrees _ _ k _ _ (Sheet.read_copy g) a
  exact (a₁.trans a₂.symm).mono (by linarith)

theorem recover (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a b : I)
    (bad : c.check x y a b = false) :
    size ((D.a (s.p.x x)).P a*T*((D.b (s.p.y y)).post id).P b) ≤ 2650*δ := by
  let f := s.read (s.p.pass x y)
  let v := (D.a (s.p.x x))
  have t := (agree D h x y e (f a)).rproj (((D.b (s.p.y y)).post id).proj b)
  have u := t.bound
  have l := lost D.toDelivered h x y e a b bad
  have top : size ((v.post f).P (f a)*T*((D.b (s.p.y y)).post id).P b) ≤ 2650*δ :=
    u.trans (by dsimp only at l; linarith only [l])
  have r : Square.Close (2650*δ) ((v.post f).P (f a)*T*((D.b (s.p.y y)).post id).P b) 0 :=
    by rwa [Square.Close,sub_zero]
  have q := r.lproj (v.proj a)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_zero,Square.Close,sub_zero] at q
  change size (v.P a * v.bunch f (f a) * _ * _) ≤ _ at q
  rw [Meter.mul_bunch,if_pos rfl] at q
  exact q

end
def trial :
    Weft.Trial c T (84800*δ) where
  P x :=
    let v := D.a (s.p.x x)
    ⟨v.P,v.ok.adj,v.ok.idem,v.ok.orth,v.ok.total⟩
  Q y := (D.b (s.p.y y)).obs id
  pos := mul_nonneg (by norm_num) D.nonneg
  test x y t a b z := by
    have u := recover D h x y t a b z
    exact (mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ 32 by norm_num)).trans (by linarith)

#print axioms trial
end Rich
end

end MIPStar.Connes.Phase3Small.Mask
