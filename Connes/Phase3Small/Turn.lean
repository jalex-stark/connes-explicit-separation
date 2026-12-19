import Connes.Phase3Small.Staging

/-! A pair of exact fourth-root phase gates. Multiplication by the first
gate creates two terms with phases 1 and i. The second gate erases this
relative phase using a sign selector. -/
namespace MIPStar.Connes.Phase3Small.Turn
open Square Matrix
open Win (sign)
open Nine (factor)
noncomputable section
variable {d k : ℕ}

def lift (p : Obs k) (f : I → ℂ) (h : ∀ a, star (f a) * f a = 1) : U k :=
  ⟨p.eval f,by
    constructor
    · rw [p.eval_star,p.eval_mul]; simp only [h,p.eval_one]
    · rw [p.eval_star,p.eval_mul]; simp only [mul_comm _ (star _),h,p.eval_one]⟩

def create (p : Obs k) (b : I) := lift p
  (fun a => if sign a 1 = sign b 1 then Complex.I else 1)
  (by intro a; dsimp only; split <;> simp)

def erase (p : Obs k) (c : Bits) := lift p
  (fun a => if c a then 1 else -Complex.I)
  (by intro a; dsimp only; split <;> simp)

theorem create_val (p : Obs k) (b : I) :
    (create p b).val = (factor/2) • (1 + (Complex.I * pm (sign b 1)) • (p.row 1).val) := by
  apply p.ext
  intro a
  unfold create lift Obs.row Obs.spin
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,
    Obs.at_right,Obs.at_right,smul_smul,← one_smul ℂ (p.P a)]
  simp only [smul_smul,mul_one,← add_smul]
  apply congrArg (fun z : ℂ => z • p.P a)
  cases h : sign a 1 <;> cases g : sign b 1 <;> simp [pm,factor] <;>
    apply Complex.ext <;> norm_num

theorem erase_val (p : Obs k) (c : Bits) :
    (erase p c).val = -Complex.I • (1 : M k) + factor • p.pick c := by
  apply p.ext
  intro a
  unfold erase lift Obs.pick
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,
    Obs.at_right,Obs.at_right,smul_smul,← add_smul]
  cases h : c a <;> simp [bit,factor]

theorem formula (X : Rect d k) (W V : M k) (s : ℂ) :
    X * ((factor/2) • (1 + (Complex.I*s) • V)) * (-Complex.I • (1 : M k) + factor • W) -
       (factor/2) • (X + s • (X*V)) =
    Complex.I • (X*W-X) - s • (X*V*W) := by
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one]
  ext i j : 1
  apply Complex.ext <;>
    simp [factor]
  all_goals ring

#print axioms formula
end
end MIPStar.Connes.Phase3Small.Turn
