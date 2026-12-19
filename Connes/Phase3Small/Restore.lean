import Connes.Phase3Small.Rich
import Connes.Phase3Small.Original

/-! Recover an ordinary four-answer trial from the two stronger bounds.
The shared tag transfers a single comparison sign or equality class. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Double (Test Slot Roles Plan)
open Shard (Sheet)
open Mux (Meter)
variable {n m : ℕ} {w : Roles} {s : Sheet n m} {c : Weft.Play n m}

namespace Original

theorem valid (e : s.Valid w c) : Valid s (frame w) c where
  first := e.first
  last := e.last
  all x y h := by
    obtain ⟨t,u,v|⟨a,b,d,f⟩⟩ := e.all x y h
    · exact ⟨t,usable u,Or.inl v⟩
    · exact ⟨t,usable u,Or.inr ⟨usable a,usable b,d,f⟩⟩

def full (p : Plan n m) : Sheet n m where
  p := p
  part _ := none
  tag u := match p.left u with
    | some x => p.mirror x
    | none => u
  bit _ := id

variable (p : Plan n m)
theorem board : (full p).board c = p.board c := by
  funext u v a b
  simp [Sheet.board,Sheet.read,full,Shard.clip]

theorem plan (e : p.Valid w c) : Valid (full p) (frame w) c where
  first x := ⟨e.first x,rfl⟩
  last := e.last
  all x y h := by
    obtain ⟨t,u,v|⟨a,b,d⟩⟩ := e.all x y h
    · exact ⟨t,usable u,Or.inl v⟩
    · have ht : (full p).tag (p.pass x y) = p.mirror x := by simp [full,t]
      refine ⟨t,usable u,Or.inr ?_⟩
      change (frame w).usable (p.x x) ((full p).tag (p.pass x y)) ∧
        (frame w).usable (p.pass x y) ((full p).tag (p.pass x y)) ∧
        (full p).sees c (p.pass x y) ∧ _
      rw [ht]
      refine ⟨usable b,usable d,?_,Or.inl rfl⟩
      intro i j z
      rw [ht] at z
      simpa [full,Plan.board,t,a,Plan.verify] using z

#print axioms plan
end Original

noncomputable section
namespace Rich
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {p : Frame}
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
end MIPStar.Connes.Phase3Small
