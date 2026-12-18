module

public import Connes.SquareMate

@[expose] public section
/-! SQUARES §3.1. Four-answer observables in a projective measurement. -/
namespace MIPStar.Connes.Square

open ThomGame.Analysis Matrix Dilate Finset
noncomputable section
variable {d : ℕ}

abbrev I := Fin 4
abbrev Bits := I → Bool

/-- A Boolean sign is negative exactly at true. -/
def pm (b : Bool) : ℂ := if b then -1 else 1
def bit (b : Bool) : ℂ := if b then 1 else 0

theorem pm_xor (b c : Bool) : pm (b ^^ c) = pm b * pm c := by
  cases b <;> cases c <;> simp [pm]

theorem pm_sq (b : Bool) : pm b * pm b = 1 := by cases b <;> simp [pm]

theorem pm_norm (b : Bool) : ‖pm b‖ = 1 := by cases b <;> simp [pm]

theorem bit_le (b : Bool) : ‖bit b‖ ≤ 1 := by cases b <;> simp [bit]

theorem pm_star (b : Bool) : star (pm b) = pm b := by cases b <;> simp [pm]

/-- One projective measurement, in ambient matrix size d. -/
structure Obs (d : ℕ) where
  P : I → M d
  ok : PVM P

namespace Obs

variable (p : Obs d)

theorem proj (i : I) : IsStarProjection (p.P i) := ⟨p.ok.idem i,p.ok.adj i⟩

/-- Functional calculus in this measurement. -/
def eval (f : I → ℂ) : M d := ∑ i, f i • p.P i

theorem ext {x y : M d} (h : ∀ i, x * p.P i = y * p.P i) : x = y := by
  have e := sum_congr (s₁ := univ) rfl (fun i _ => h i)
  rwa [← Finset.mul_sum, ← Finset.mul_sum,p.ok.total,mul_one,mul_one] at e

theorem at_right (f : I → ℂ) (a : I) : p.eval f * p.P a = f a • p.P a := by
  rw [eval,Finset.sum_mul,sum_eq_single a]
  · rw [smul_mul_assoc,p.ok.idem a]
  · intro b _ h; rw [smul_mul_assoc,p.ok.orth b a h,smul_zero]
  · simp

theorem at_left (f : I → ℂ) (a : I) : p.P a * p.eval f = f a • p.P a := by
  rw [eval,Finset.mul_sum,sum_eq_single a]
  · rw [mul_smul_comm,p.ok.idem a]
  · intro b _ h; rw [mul_smul_comm,p.ok.orth a b (Ne.symm h),smul_zero]
  · simp

theorem eval_mul (f g : I → ℂ) : p.eval f * p.eval g = p.eval (fun i => f i * g i) := by
  apply p.ext
  intro i
  rw [mul_assoc,at_right,at_right,mul_smul_comm,at_right,smul_smul,mul_comm (g i)]

theorem eval_star (f : I → ℂ) : star (p.eval f) = p.eval (fun i => star (f i)) := by
  change (p.eval f)ᴴ = _
  simp only [eval,conjTranspose_sum,conjTranspose_smul,p.ok.adj]

theorem eval_one : p.eval (fun _ => 1) = 1 := by
  simp only [eval,one_smul,p.ok.total]

theorem eval_neg (f : I → ℂ) : p.eval (fun i => -f i) = -p.eval f := by
  simp only [eval,neg_smul,sum_neg_distrib]

/-- Signed unitary associated to an answer bit. -/
def spin (b : Bits) : U d :=
  ⟨p.eval (fun i => pm (b i)), by
    constructor <;> simp only [eval_star,pm_star,eval_mul,pm_sq,eval_one]⟩

theorem spin_mul (b c : Bits) :
    p.spin b * p.spin c = p.spin (fun i => b i ^^ c i) := by
  apply Subtype.ext
  change p.eval (fun i => pm (b i)) * p.eval (fun i => pm (c i)) =
    p.eval (fun i => pm (b i ^^ c i))
  rw [eval_mul]
  simp only [pm_xor]

theorem spin_inv (b : Bits) : (p.spin b)⁻¹ = p.spin b := by
  apply Subtype.ext
  change star (p.eval (fun i => pm (b i))) = p.eval (fun i => pm (b i))
  rw [eval_star]
  simp only [pm_star]

theorem spin_sq (b : Bits) : p.spin b * p.spin b = 1 := by
  simpa only [spin_inv] using inv_mul_cancel (p.spin b)

theorem spin_comm (b c : Bits) : p.spin b * p.spin c = p.spin c * p.spin b := by
  rw [spin_mul,spin_mul]
  congr 1
  funext i
  exact Bool.xor_comm _ _

theorem spin_not (b : Bits) : p.spin (fun i => !(b i)) = -p.spin b := by
  apply Subtype.ext
  change p.eval (fun i => pm (!(b i))) = -p.eval (fun i => pm (b i))
  rw [← eval_neg]
  congr 1
  funext i
  cases b i <;> simp [pm]

/-- Project onto the outcomes marked true. -/
def pick (b : Bits) := p.eval (fun i => bit (b i))

theorem pick_proj (b : Bits) : IsStarProjection (p.pick b) := by
  constructor
  · change p.eval _ * p.eval _ = p.eval _
    rw [eval_mul]
    congr 1
    funext i
    cases b i <;> simp [bit]
  · change star (p.eval _) = p.eval _
    rw [eval_star]
    congr 1
    funext i
    cases b i <;> simp [bit]

theorem pick_not (b : Bits) : p.pick b + p.pick (fun i => !(b i)) = 1 := by
  apply p.ext
  intro i
  rw [add_mul,pick,pick,at_right,at_right,one_mul]
  cases b i <;> simp [bit]

#print axioms spin_mul
#print axioms pick_proj

end Obs
end
end MIPStar.Connes.Square
