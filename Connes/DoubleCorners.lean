module

public import Connes.DoublePaths

@[expose] public section
/-! DOUBLE §2. The first two signs determine a four-valued report.
Use the same ordered pair of remote projections for all copies.
The remote projections need not commute. -/
namespace MIPStar.Connes.Double
open Square Matrix
open Duo (Site edge)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Roles} {c : Test}

theorem pair (p : Meter Letter d) (i : I) :
    (cut p (bitA 0)).P (bitA 0 i) * (cut p (bitA 1)).P (bitA 1 i) =
      (p.post Prod.fst).P i := by
  let t := p.post Prod.fst
  change t.bunch (bitA 0) _ * t.bunch (bitA 1) _ = t.P i
  apply t.ext
  intro a
  rw [Matrix.mul_assoc,Meter.bunch_mul]
  by_cases h : a = i
  · rw [h,ite_eq_left rfl,Meter.bunch_mul,ite_eq_left rfl,t.ok.idem]
  rw [t.ok.orth _ _ (Ne.symm h)]
  split
  · rename_i e
    rw [Meter.bunch_mul,ite_eq_right]
    intro f
    exact h ((by decide : ∀ x y : I, bitA 0 x = bitA 0 y → bitA 1 x = bitA 1 y → x=y)
      a i f e)
  rw [Matrix.mul_zero]

theorem pairB (p : Meter Letter d) (j : J) (i : I) :
    (cut p (bitB j 0)).P (bitB j 0 i) * (cut p (bitB j 1)).P (bitB j 1 i) =
      (p.post Prod.fst).P i := by
  have z : ∀ j, bitB j 0 = bitA 0 ∧ bitB j 1 = bitA 1 := by decide
  rw [(z j).1,(z j).2,pair]

theorem join {A B : M d} {C D : M k}
    (a : IsStarProjection A) (f : IsStarProjection D)
    (h : Square.Close δ (A*T) (T*C)) (l : Square.Close δ (B*T) (T*D)) :
    Square.Close (2*δ) (A*B*T) (T*(C*D)) := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc T]
  have s := l.lproj a
  rw [← Matrix.mul_assoc _ T] at s
  exact (s.trans (h.rproj f)).mono (by linarith)

theorem separate (p : Meter Letter d) (q : Meter Letter k) (f g : Bits) (a b : I)
    (bad : f a ≠ g b) (h : Square.Close δ ((cut p f).P (f a)*T) (T*(cut q g).P (f a))) :
    size ((p.post Prod.fst).P a * T * (q.post Prod.fst).P b) ≤ δ := by
  have s := (h.lproj ((p.post Prod.fst).proj a)).rproj ((q.post Prod.fst).proj b)
  change Square.Close δ (_ * ((p.post Prod.fst).bunch f (f a) * T) * _)
    (_ * (T * (q.post Prod.fst).bunch g (f a)) * _) at s
  rw [← Matrix.mul_assoc _ _ T,Meter.mul_bunch,ite_eq_left rfl,Matrix.mul_assoc _ (T * _),
    Matrix.mul_assoc T,Meter.bunch_mul,ite_eq_right bad.symm,Matrix.mul_zero,Matrix.mul_zero,
    Square.Close,sub_zero] at s
  exact s

#print axioms separate
#print axioms pair
#print axioms join
end
end MIPStar.Connes.Double
