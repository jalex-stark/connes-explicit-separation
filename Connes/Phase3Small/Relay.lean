import Connes.Phase3Small.BranchResult

/-! A delivery may use an auxiliary row and column jointly.
Move a function of the primary row to the auxiliary column and
back to the other row, then apply the final rejected rectangle.
Each side can use its own local alphabet projection. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Double (Slot Plan Test)
open Mux (Meter)

structure Relay (n m : ℕ) where
  p : Plan n m
  left : Slot → Square.I → Square.I
  right : Slot → Square.I → Square.I
  via : Fin n → Fin m → Slot
  row : Fin n → Fin m → Square.I → Square.I
  col : Fin n → Fin m → Square.I → Square.I

namespace Relay
variable {n m : ℕ} (s : Relay n m) (w : Mask) (c : Weft.Play n m)

def board : Test := fun u v a b =>
  decide (∃ i j : I, s.left u i = s.left u a ∧ s.right v j = s.right v b ∧
    s.p.board c u v i j = true)

def covers (x : Fin n) (y : Fin m) : Prop :=
  let u := s.p.pass x y
  let v := s.via x y
  let f := s.row x y
  let g := s.col x y
  w.usable u (s.p.y y) ∧
    (u = s.p.x x ∨ (w.usable (s.p.x x) v ∧ w.usable u v ∧
      (∀ i j, s.board c (s.p.x x) v i j = true → f i = g j) ∧
      (∀ i j, s.board c u v i j = true → f i = g j))) ∧
    ∀ a b i, f i = f a → s.board c u (s.p.y y) i b = true → c.check x y a b = true

instance (x : Fin n) (y : Fin m) : Decidable (covers s w c x y) := by
  unfold covers
  dsimp only
  infer_instance

def Valid := ∀ x, ∀ y ∈ c.choices x, s.covers w c x y

theorem validate
    (h : ∀ i, (c.choices i).all (fun j => decide (s.covers w c i j)) = true) :
    s.Valid w c := fun i j hj => of_decide_eq_true ((List.all_eq_true.mp (h i)) j hj)

noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask}
    {c : Weft.Play n m} {s : Relay n m}

variable (D : Mask.Rich w (s.board c) T δ) (h : s.Valid w c)
section
include D h

theorem agree (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a : I) :
    let u := s.p.pass x y
    let f := s.row x y
    Square.Close (1804*δ) (((D.a (s.p.x x)).post f).P a*T) (((D.a u).post f).P a*T) := by
  obtain ⟨_,v|⟨l,k,g,z⟩,_⟩ := h x y e
  · dsimp only
    rw [v]
    exact (Square.Close.refl _).mono (by linarith only [D.nonneg])
  have a₁ := D.agrees _ _ l _ _ g a
  have a₂ := D.agrees _ _ k _ _ z a
  exact (a₁.trans a₂.symm).mono (by linarith)

theorem lost (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a b : I)
    (bad : c.check x y a b = false) :
    let u := s.p.pass x y
    let f := s.row x y
    size (((D.a u).post f).P (f a)*T*((D.b (s.p.y y)).post id).P b) ≤ 846*δ := by
  obtain ⟨k,_,g⟩ := h x y e
  apply D.hit _ _ k
  intro i j hi hj
  change j = b at hj
  subst j
  exact Bool.eq_false_iff.mpr fun t => Bool.false_ne_true (bad.symm.trans (g a b i hi t))

theorem recover (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a b : I)
    (bad : c.check x y a b = false) :
    size ((D.a (s.p.x x)).P a*T*((D.b (s.p.y y)).post id).P b) ≤ 2650*δ := by
  let f := s.row x y
  let v := (D.a (s.p.x x))
  have t := (agree D h x y e (f a)).rproj (((D.b (s.p.y y)).post id).proj b)
  have u := t.bound
  have l := lost D h x y e a b bad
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
end
end Relay
end MIPStar.Connes.Phase3Small
