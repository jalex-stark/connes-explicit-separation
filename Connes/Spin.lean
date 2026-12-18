module

public import Connes.SevenSpec
public import Connes.Toggle

@[expose] public section
/-! A six-generator action. Cyclic monomial substitution and one
shear replace the entire family of exponent changes. -/
namespace MIPStar.ConnesSeven
open ConnesModel ConnesRel

section
variable {G H : Type*} [Group G] [Group H] {a b c r t y : G}

theorem map_ad (f : G →* H) (u v : G) : f (ad u v) = ad (f u) (f v) := by
  rw [ad, map_mul, map_mul, map_inv, ad]

theorem map_ck (f : G →* H) (u v : G) : f (ck u v) = ck (f u) (f v) := by
  rw [ck, map_mul, map_mul, map_inv, map_mul, ck]

/-- All relations pass to any homomorphic image. -/
theorem Data.map (h : Data a b c r t y) (f : G →* H) :
    Data (f a) (f b) (f c) (f r) (f t) (f y) := by
  cases h
  constructor <;> simp only [← map_ck, ← map_ad, ← map_inv, ← map_pow, ← map_mul]
  all_goals
    first
    | apply congrArg f; assumption
    | rw [← map_one f]; apply congrArg f; assumption

/-- Pull back through an injection. -/
theorem Data.pull (f : G →* H) (hf : Function.Injective f)
    (h : Data (f a) (f b) (f c) (f r) (f t) (f y)) : Data a b c r t y := by
  cases h
  constructor <;> apply hf <;>
    simp only [map_mul, map_ck, map_ad, map_pow, map_inv, map_one] <;> assumption

/-- Only four commutations with y are required. -/
theorem Data.replace (h : Data a b c r t y) (v : G) (ha : v*a = a*v) (hb : v*b = b*v)
    (hc : v*c = c*v) (hr : v*r = r*v) : Data a b c r t v := by
  cases h
  constructor <;> assumption

theorem ck_cm (u v : G) : ck u v = cm u v := formula _ _
theorem ad_eq (u v : G) : ad u v = MulAut.conj u v := rfl

end

/-- The cyclic permutation of the exponent lattice. -/
def spin : AddAut Z where
  toFun p := (p.2.2,p.1,p.2.1)
  invFun p := (p.2.1,p.2.2,p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Rotate all three exponent axes. -/
def R := rho spin

/-- Two constant row additions and one shifted row addition. -/
def A := x .r23 .z
/-- The constant elementary matrix in position 31. -/
def B := x .r31 .z
/-- The first positive coefficient in position 12. -/
def C := x .r12 .u
/-- The forward exponent shear. -/
def T := s .r12

theorem spin3 : R ^ 3 = 1 := by
  have e : spin ^ 3 = 1 := by
    rw [pow_succ, pow_two]
    rfl
  rw [R, ← map_pow, e, map_one]

theorem spin_a : ad R A = A := conj_sh _ _ _
theorem spin_b : ad R B = B := conj_sh _ _ _
theorem spin_c : ad R C = x .r12 .v := conj_sh _ _ _
theorem spin_back : ad R⁻¹ C = x .r12 .w := by
  rw [R, ← map_inv, C, x, ad_eq, conj_sh]
  rfl

theorem spin_t : ad R T = s .r23 := by
  rw [R, T, s, s, ← map_ad]
  rfl

theorem spin_rev : ad R⁻¹ T = s .r31 := by
  rw [R, T, s, s, ← map_inv, ← map_ad]
  rfl

private theorem mul_eq {G : Type*} [Group G] {u v : G} (h : ad u v = v) : u*v = v*u :=
  mul_inv_eq_iff_eq_mul.mp h

/-- The only mixed action needed here sends x₂ to x₁ x₂. -/
theorem mixed : ad T (x .r12 .v) = ck (ck C A) (ck B (x .r12 .v)) := by
  rw [C, A, B, ck_cm, ck_cm, ck_cm, model.p123.e2, model.p312.e3]
  have h := model.p132.action .r12 false .v
  change ad T (x .r12 .v) = cm (x .r13 .v) (x .r32 .u) at h
  rw [h, root_x .o132, root_x .o132, add_comm (idx .v)]

/-- The base linear operators obey all relations before adding the bit. -/
theorem linear : Data A B C R T 1 := by
  constructor
  · exact model.p231.e0 _
  · exact model.p312.e0 _
  · exact model.p123.e0 _
  · rw [spin_c]
    exact (comm_iff _ _).mp (model.p123.e1a _ _)
  · rw [ck_cm]
    exact (comm_iff _ _).mp (model.p231.e4a _ _ _)
  · rw [ck_cm]
    exact (comm_iff _ _).mp (model.p231.e4b _ _ _)
  · rw [ck_cm]
    exact (comm_iff _ _).mp (model.p123.e4b _ _ _)
  · rw [ck_cm]
    exact (comm_iff _ _).mp (model.p123.e4a _ _ _)
  · rw [ck_cm, spin_c]
    exact (comm_iff _ _).mp (model.p123.e4a _ _ _)
  · rw [ck_cm, spin_back]
    exact (comm_iff _ _).mp (model.p123.e4a _ _ _)
  · rw [ck_cm]
    exact (comm_iff _ _).mp (model.p312.e4a _ _ _)
  · rw [ck_cm]
    exact (comm_iff _ _).mp (model.p312.e4b _ _ _)
  · rw [ck_cm, spin_c]
    exact (comm_iff _ _).mp (model.p312.e4b _ _ _)
  · rw [ck_cm, spin_back]
    exact (comm_iff _ _).mp (model.p312.e4b _ _ _)
  · exact spin3
  · rw [spin_t, T, ck_cm, model.s123.ab]
    exact (comm_iff _ _).mp model.s123.ac
  · rw [spin_t, T, ck_cm, model.s123.ab]
    exact (comm_iff _ _).mp model.s123.bc
  · rw [spin_t, spin_rev, T, ck_cm, ck_cm, ck_cm, model.s123.ab, model.s231.ab]
    exact model.s213.ab
  · exact mul_eq spin_a
  · exact mul_eq spin_b
  · exact mul_eq (model.p213.action .r12 false .z)
  · exact mul_eq (model.p321.action .r12 false .z)
  · exact mul_eq (model.p132.action .r12 false .u)
  · rw [spin_back]
    exact mul_eq (model.p132.action .r12 false .w)
  · rw [spin_c]
    exact mixed
  all_goals rw [one_mul, mul_one]

#print axioms linear

end MIPStar.ConnesSeven
