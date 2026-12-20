import Connes.GapFormal.PlaneCommon

/-! costlines.tex, lem:planes. Interpolation after multiplying by a locator. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


variable (r c : F → F[X])

/-- Grid cells where the proposed row and column disagree (lem:planes). -/
def bad [Fintype F] : Finset (F × F) :=
  univ.filter fun z => (r z.2).eval z.1 ≠ (c z.1).eval z.2

/-- Uniform degree bound on a family of row polynomials (lem:planes). -/
def Bounds (d : ℕ) (r : F → F[X]) : Prop := ∀ y, (r y).natDegree ≤ d

/-- Require equality after multiplication by the specialized locator (lem:planes). -/
def Agrees (U H : F[X][Y]) (r : F → F[X]) : Prop :=
  ∀ y, row H y = row U y * r y

/-- Bound the row degree after multiplication by a locator (lem:planes). -/
lemma times_degree {U : F[X][Y]} (h : dx U ≤ a) (k : Bounds d r) (y : F) :
    (row U y * r y).natDegree ≤ a+d :=
  natDegree_mul_le.trans (Nat.add_le_add ((row_degree _ _).trans h) (k y))

variable [Fintype F]

/-- Construct a common interpolant for both families multiplied by a nonzero locator
(lem:planes). -/
theorem multiplied (hr : Bounds d r) (hc : Bounds d c) (ha : a+d < Fintype.card F)
    (hb : b+d < Fintype.card F) (h : #(bad r c) < (a+1)*(b+1)) :
    ∃ U H : F[X][Y], U ≠ 0 ∧ dx U ≤ a ∧ dy U ≤ b ∧ dx H ≤ a+d ∧ dy H ≤ b+d ∧
      Agrees U H r ∧ Agrees (swap U) (swap H) c := by
  obtain ⟨U,u,i,j,k⟩ := locator _ h
  have e (x y : F) : (row U y * r y).eval x = (row (swap U) x * c x).eval y := by
    rw [eval_mul,eval_mul,swap_eval]
    by_cases v : (r y).eval x = (c x).eval y
    · rw [v]
    have z : (row U y).eval x = 0 := k (x,y) (mem_filter.mpr ⟨mem_univ _,v⟩)
    rw [z,zero_mul,zero_mul]
  obtain ⟨H,w,t,l,m⟩ := common _ _ (times_degree r i hr)
    (times_degree c ((dx_swap U).le.trans j) hc) e ha hb
  exact ⟨U,H,u,i,j,w,t,l,m⟩

#print axioms multiplied
end MIPStar.GapFormal.ScalePrice.Plane
