import Connes.Dinur.ShiftCost

/-! From the scalar common-vector and entropy estimates in communication.pdf
to an arbitrary family of affine tests on the actual law of failure counts. -/
namespace MIPStar.Connes.Dinur.Transfer
open Real CountLaw Finset
noncomputable section
set_option maxHeartbeats 1800000

/-- gap = rho times the address gap divided by total measured price.
extra covers the independent component's variation times gap. -/
structure Rates where
  gap : ℝ
  b2 : ℝ
  extra : ℝ
  var : ℝ
  gd : 0 ≤ gap
  bd : 0 ≤ b2
  ed : 0 ≤ extra
  vd : 0 ≤ var

structure Price where
  h : ℝ
  t : ℝ
  u : ℝ

def H (r : Rates) (a : Price) : ℝ := a.h*(1+r.b2/a.t)
def B (r : Rates) (a : Price) : ℝ := a.t+r.b2+r.extra

structure Pays (r : Rates) (a : Price) (g l : ℝ) : Prop where
  hn : 0 < a.h
  tn : 0 < a.t
  un : 0 < a.u
  gain : H r a*g ≤ (1-a.u)*r.gap
  charge : 2*B r a+r.gap*(3/2*r.var/(4*a.u)) ≤ H r a*l

/-- y is squared norm of the common vector and w the variation. The
entropy charges e,f already include the two mixture probabilities.
p and q are pass probabilities at j and j+1. -/
structure Trial (r : Rates) (a : Price) (p q m : ℝ) where
  e : ℝ
  f : ℝ
  y : ℝ
  w : ℝ
  ep : 0 ≤ e
  fp : 0 ≤ f
  yp : 0 ≤ y
  cost : √(r.gap*y) ≤ √(a.h*(p-q)+a.t*e) + √(r.b2*f)
  independent : r.gap*w ≤ r.extra*f
  covariance : m*(p-y-w)^2 ≤ r.var*(p*(1-p))
  entropy : m*(e+f) ≤ 2*(-p*log p)

variable {r : Rates} {a : Price} {p q m g l : ℝ}

theorem Trial.linear (s : Trial r a p q m) (c : Pays r a g l) (dec : q ≤ p) :
    r.gap*(s.y+s.w) ≤ H r a*(p-q)+B r a*(s.e+s.f) := by
  have he := s.ep
  have hp := c.hn
  have ht := c.tn
  have hy := mul_nonneg r.gd s.yp
  have hx := add_nonneg (mul_nonneg hp.le (sub_nonneg.mpr dec)) (mul_nonneg ht.le he)
  have h := (pow_le_pow_left₀ (sqrt_nonneg _) s.cost 2).trans (roots ht r.bd hx s.fp)
  rw [sq_sqrt hy] at h
  have eq : (1+r.b2/a.t)*a.t = a.t+r.b2 := by field_simp
  unfold H B
  rw [mul_add,← mul_assoc,← mul_assoc,eq] at h
  linarith only [h,s.independent,mul_nonneg r.ed he]

theorem Trial.affine (s : Trial r a p q m) (c : Pays r a g l)
    (lo : 0.49 ≤ p) (hi : p ≤ 1) (dec : q ≤ p) (mn : 0 ≤ m) :
    p*(g*m+l*log p) ≤ (p-q)*m := by
  have pn : 0 ≤ p := by linarith
  have ht := c.tn
  have hh := c.hn
  have hb := r.bd
  have he := r.ed
  have pos : 0 < H r a := by unfold H; positivity
  have bn : 0 ≤ B r a := by unfold B; positivity
  have en : 0 ≤ -p*log p :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr pn) (log_nonpos pn hi)
  have one := mul_le_mul_of_nonneg_right c.gain (mul_nonneg pn mn)
  have two := mul_le_mul_of_nonneg_left (shift lo hi mn c.un r.vd s.covariance) r.gd
  have three := mul_le_mul_of_nonneg_right (s.linear c dec) mn
  have four := mul_le_mul_of_nonneg_left s.entropy bn
  have five := mul_le_mul_of_nonneg_right c.charge en
  apply le_of_mul_le_mul_left _ pos
  linarith only [one,two,three,four,five]

/-- Failure counts are sufficient to obtain all pass probabilities and losses. -/
structure Counts (N : ℕ) (p : ℕ → ℝ) : Prop where
  pos : ∀ f ≤ N, 0 ≤ p f
  mass : ∑ f ∈ range (N+1), p f = 1

variable {N : ℕ} {law : ℕ → ℝ} {j : ℕ}

theorem Counts.dec (s : Counts N law) (hj : j < N) :
    pass N law (j+1) ≤ pass N law j := by
  have m : 0 < (N:ℝ)-j := sub_pos.mpr (by exact_mod_cast hj)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ m
  rw [moment hj]
  exact sum_nonneg fun f hf => mul_nonneg
    (mul_nonneg (s.pos f (Nat.le_of_lt_succ (mem_range.mp hf)))
     (avoid_nonneg _ _ _)) (by positivity)

theorem Counts.interval (s : Counts N law) (hj : j ≤ N) :
    law 0 ≤ pass N law j ∧ pass N law j ≤ 1 := by
  constructor
  · induction hj using Nat.decreasingInduction with
    | self => exact (all_tests _ _).ge
    | of_succ i hi ih => exact ih.trans (s.dec hi)
  · induction j with
    | zero => simpa [pass,avoid] using s.mass.le
    | succ i ih => exact (s.dec hj).trans (ih (Nat.le_of_succ_le hj))

structure Admissible (N : ℕ) (r : Rates) (a : Price) (c : Cut) : Prop where
  index : c.j < N
  slope : 0 ≤ c.slope
  weight : 0 ≤ c.weight
  pays : Pays r a c.gain c.slope

def AtRow (N : ℕ) (law : ℕ → ℝ) (r : Rates) (a : Price) (c : Cut) : Prop :=
  Nonempty (Trial r a (pass N law c.j) (pass N law (c.j+1)) ((N:ℝ)-c.j))

theorem Counts.valid {c : Cut} (s : Counts N law) (lo : 0.49 ≤ law 0)
    (ok : Admissible N r a c) (data : AtRow N law r a c) :
    c.Valid N law := by
  obtain ⟨t⟩ := data
  obtain ⟨x,y⟩ := s.interval ok.index.le
  have m : 0 < (N:ℝ)-c.j := sub_pos.mpr (by exact_mod_cast ok.index)
  exact ⟨ok.index,ok.slope,ok.weight,t.affine ok.pays (lo.trans x) y (s.dec ok.index) m.le⟩

#print axioms Trial.linear
#print axioms Trial.affine
#print axioms Counts.interval
#print axioms Counts.valid
end
end MIPStar.Connes.Dinur.Transfer
