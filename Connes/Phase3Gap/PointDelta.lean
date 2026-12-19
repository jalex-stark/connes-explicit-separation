import Connes.Phase3Gap.PointRaw

/-! Replacing both arguments of a commutator on the rectangular
vector pays only the moves on the first copy. -/
namespace MIPStar.Connes.Phase3Gap.Point
open ConnesSeven Crest Square Crown
noncomputable section
variable {d k i j a b : ℕ} {Z : Rect d k} {η : ℝ}
    {x y r s : U d} {u v : U k}

theorem comm (p : Bound Z η i x y) (q : Bound Z η j r s)
    (f : Moves Z η a x u) (g : Moves Z η b r v) :
    Bound Z η (2*i+2*j+4*a+6*b) (ck x r) (ck y s) := by
  rw [formula,formula,show 2*i+2*j+4*a+6*b =
      i+2*b+j+2*a+(i+2*a)+2*b+(j+2*b) by omega]
  exact ((p.mul q g).mul (p.inv f) f.inv).mul (q.inv g) g.inv

theorem act (p : Bound Z η i x y) (q : Bound Z η j r s)
    (f : Moves Z η a x u) (g : Moves Z η b r v) :
    Bound Z η (2*i+j+4*a+2*b) (ad x r) (ad y s) := by
  rw [show 2*i+j+4*a+2*b = i+2*b+j+2*a+(i+2*a) by omega]
  exact (p.mul q g).mul (p.inv f) f.inv

theorem conj (h : Bound Z η i x y) (g : Moves Z η b r v) :
    Bound Z η (i+2*b) (ad r x) (ad r y) :=
  (h.left r).right g.inv

theorem joins (p : Bound Z η i (y*x) r) (q : Bound Z η j (x*y*r⁻¹) s)
    (f : Moves Z η a x u) (g : Moves Z η b y v) :
    Bound Z η (i+2*(b+a)+j) (ck x y) s :=
  ((p.inv (g.mul f)).left (x*y)).trans q

theorem adStep (f : Moves Z η a x u) (g : Moves Z η b y v) :
    Moves Z η (2*a+b) (ad x y) (ad u v) := by
  rw [show 2*a+b=a+b+a by omega]
  exact (f.mul g).mul f.inv

theorem ckStep (f : Moves Z η a x u) (g : Moves Z η b y v) :
    Moves Z η (2*(a+b)) (ck x y) (ck u v) := by
  rw [show 2*(a+b)=a+b+(b+a) by omega]
  exact (f.mul g).mul (g.mul f).inv

theorem cubeStep (f : Moves Z η a x u) :
    Moves Z η (3*a) (x^3) (u^3) := by
  rw [show 3*a=a+a+a by omega,pow_succ,pow_succ u,pow_two,pow_two]
  exact (f.mul f).mul f

variable {B : Base d} {C : Base k}

theorem goBack (h : Bound Z η i (ck B.z B.a) 1)
    (f : Moves Z η a B.a C.a) (g : Moves Z η b B.y C.y) :
    Bound Z η (i+2*a+2*b) B.c (ad B.y⁻¹ B.a) := by
  rw [formula,← ad] at h
  have z := conj (h.strip f) g.inv
  rw [show ad B.z B.a = ad B.y B.c by
    simp only [Base.c,Base.b,Base.z,ad,pow_succ,pow_zero,one_mul,mul_inv_rev,mul_assoc],
    ad_cancel'] at z
  exact z

theorem spinBack (B : Base d) :
    ck (ad B.y⁻¹ B.a) B.a = ad B.y⁻¹ (ck B.a B.b) := by
  simp only [Base.b,ck,ad]
  group

#print axioms comm
#print axioms act
#print axioms joins
#print axioms goBack
end
end MIPStar.Connes.Phase3Gap.Point
