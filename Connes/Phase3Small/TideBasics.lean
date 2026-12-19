import Connes.Phase3Small.CoastCost
import Connes.FocusAttempt

/-! Read the payload comparisons without first weakening them to
bounds on individual cells. In particular the right event can be an
arbitrary set of replies rejected for a fixed left reply. -/
namespace MIPStar.Connes.Phase3Small.Tide
open Square Matrix Finset Weft
open Win (sign)
open Mux (Meter)
noncomputable section
variable {d k n m : ℕ} {T : Rect d k} {δ : ℝ}
  {w : Mask} {r : w.p.Centers} {s : Relay n m} {o : Weft.Play n m}

def plain (p : Meter I d) : Obs d :=
  ⟨p.P,p.ok.adj,p.ok.idem,p.ok.orth,p.ok.total⟩

theorem pick (p : Meter I d) (f : Bits) :
    (plain p).pick f = (p.post f).P true := by
  change (∑ i, bit (f i) • p.P i) = p.bunch f true
  apply sum_congr rfl
  intro i _
  cases f i <;> simp [bit]

theorem whole (p : Meter I k) : p.obs id = plain p := by
  have h : (p.obs id).P = p.P := by
    funext i
    change p.bunch id i = _
    simp [Meter.bunch]
  have g : (p.obs id).P = (plain p).P := h
  exact (by
    generalize p.obs id = x at g ⊢
    generalize plain p = y at g ⊢
    cases x; cases y
    simp_all)

def enc (j : J) (a : I) : I := if sign a j then 1 else 0
def tag (v : Bool) : I := if v then 1 else 0

theorem part_tag (p : Meter I d) (j : J) (v : Bool) :
    part (plain p) j v = (p.post (enc j)).P (tag v) := by
  rw [Weft.expand,Finset.sum_filter]
  change (∑ i, if sign i j = v then p.P i else 0) = p.bunch (enc j) (tag v)
  apply sum_congr rfl
  intro i _
  unfold enc tag
  cases sign i j <;> cases v <;> simp

theorem part_sign (p : Meter I d) (j : J) (v : Bool) :
    part (plain p) j v = (p.post (fun a => sign a j)).P v := by
  rw [Weft.expand,Finset.sum_filter]
  rfl

variable (D : Coast.Rates (w:=w) r (s.board o) T δ) (h : s.Valid w o)
    (paid : Coast.Paid (w:=w) r s o 600000)
include D h

omit D in
theorem direct (x : Fin n) (y : Fin m) (e : y ∈ o.choices x)
    (u : s.p.pass x y = s.p.x x) :
    w.usable (s.p.x x) (s.p.y y) ∧
    ∀ a b, s.board o (s.p.x x) (s.p.y y) a b = true → o.check x y a b = true := by
  obtain ⟨a,_,q⟩ := h x y e
  rw [u] at a q
  exact ⟨a,fun i j t => q _ _ _ rfl t⟩

include paid in
theorem row (x : Fin n) (y : Fin m) (e : y ∈ o.choices x)
    (a : I) (g : Bits) (bad : ∀ j, g j = true → o.check x y a j = false) :
    size ((D.a (s.p.x x)).P a*T*(plain (D.b (s.p.y y))).pick g) ≤ 60000*δ := by
  let f := s.row x y
  let v := D.a (s.p.x x)
  let z := s.p.pass x y
  let B := D.b (s.p.y y)
  have l : size (((D.a z).post f).P (f a)*T*(B.post g).P true) ≤
      (Coast.hitCost (w:=w) r z (s.p.y y) : ℝ)/10*δ := by
    obtain ⟨k,_,q⟩ := h x y e
    apply D.hit _ _ k
    intro i j hi hj
    exact Bool.eq_false_iff.mpr fun t => Bool.false_ne_true ((bad j hj).symm.trans (q a j i hi t))
  have t := (Coast.agree D h x y e (f a)).rproj ((B.post g).proj true)
  have q : (Coast.extra (w:=w) r s x y : ℝ) + Coast.hitCost (w:=w) r z (s.p.y y) ≤ 600000 := by
    exact_mod_cast paid x y e
  have top : size ((v.post f).P (f a)*T*(B.post g).P true) ≤ 60000*δ :=
    t.bound.trans (by linarith only [l,mul_le_mul_of_nonneg_right q D.nonneg])
  have a₁ := restrict_factor top (v.proj a)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at a₁
  change size (v.P a * v.bunch f (f a) * _ * _) ≤ _ at a₁
  rw [Meter.mul_bunch,if_pos rfl] at a₁
  rw [pick]
  exact a₁

#print axioms row
end
end MIPStar.Connes.Phase3Small.Tide
