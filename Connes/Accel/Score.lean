module

public import Connes.Accel.ShearMean
public import Connes.Accel.LampMean
public import Connes.Accel.Path

@[expose] public section
/-! A single positive linear functional dominates the two gap defects
and each of the remaining rotation, propagation and output tests. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {X Y : CMatrix d} (B : Base d)

abbrev SmallSlot := Fin 3 ⊕ (Fin 5 × Fin 11) ⊕ Fin 26

def smallTest : SmallSlot → Test d :=
  Sum.elim (rotation B) (Sum.elim (propagation B) (targetTest B))

def extras : CMatrix d →ₗ[ℝ] ℝ := ∑ s, probe (smallTest B s)

theorem extras_pos (hp : 0 ≤ X) : 0 ≤ extras B X := by
  rw [extras, LinearMap.sum_apply]
  exact sum_nonneg fun _ _ => probe_pos _ hp

theorem extras_le {b : ℝ} (h : ∀ s, probe (smallTest B s) X ≤ b) :
    extras B X ≤ 84*b := by
  rw [extras,LinearMap.sum_apply]
  exact (sum_le_sum (s:=univ) fun s _ => h s).trans_eq (by
    simp only [sum_const,card_univ,SmallSlot,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_fin,nsmul_eq_mul]; norm_num)

theorem extras_bound (hp : 0 ≤ X) (hu : X ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (h : extras B X ≤ e^2) : Passed X e (smallTest B) := by
  rw [extras,LinearMap.sum_apply] at h
  intro s
  refine (sq_le_sq₀ (hsNorm_nonneg _) he).mp ?_
  have v := single_le_sum (f:=fun j => probe (smallTest B j) X)
    (fun j _ => probe_pos (smallTest B j) hp) (mem_univ s)
  exact (sq_le_price (smallTest B s).1 (smallTest B s).2 hp hu).trans (v.trans h)

def score : CMatrix d →ₗ[ℝ] ℝ :=
  (1/2:ℝ) • toll B.shears + (1/12:ℝ) • lamp B + (1/64:ℝ) • extras B

theorem score_eval (X : CMatrix d) :
    score B X = (1/2)*toll B.shears X + (1/12)*lamp B X + (1/64)*extras B X := by
  simp only [score,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem score_pos (hp : 0 ≤ X) : 0 ≤ score B X := by
  rw [score_eval]
  linarith only [toll_pos B.shears hp,lamp_pos B hp,extras_pos B hp]

theorem score_mono (h : Y ≤ X) : score B Y ≤ score B X := by
  have t := score_pos B (sub_nonneg.mpr h)
  rw [map_sub] at t
  exact sub_nonneg.mp t

theorem score_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ s, probe (tests B s) X ≤ b) :
    score B X ≤ 11*b := by
  have ht := toll_le (X:=X) (b:=b) B.shears fun i => h (.inl i)
  have hl := lamp_le (X:=X) (r:=b) B fun i => h (.inr (.inl i))
  have he := extras_le (X:=X) (b:=b) B fun i => h (.inr (.inr i))
  rw [score_eval]
  linarith only [hb,ht,hl,he]

theorem score_tested (hp : 0 ≤ X) (hu : X ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (h : score B X ≤ e^2) : Passed X (8*e) (smallTest B) := by
  apply extras_bound B hp hu (by positivity)
  rw [score_eval] at h
  linarith only [h,toll_pos B.shears hp,lamp_pos B hp]

theorem score_shear (hp : 0 ≤ X) (hu : X ≤ 1) :
    Gap B.shears (512*Real.sqrt (score B X)) X := by
  rw [Gap,mul_pow,Real.sq_sqrt (score_pos B hp),score_eval]
  linarith only [shear_mean B.shears hp hu,lamp_pos B hp,extras_pos B hp]

theorem score_lamp [NeZero d] (hp : 0 ≤ X) (hu : X ≤ 1) :
    Gap B.powers (512*Real.sqrt (score B X)) X := by
  rw [Gap,mul_pow,Real.sq_sqrt (score_pos B hp),score_eval]
  linarith only [lamp_gap B hp hu,lamp_pos B hp,toll_pos B.shears hp,extras_pos B hp]

#print axioms score_le
#print axioms score_shear
#print axioms score_lamp
end
end MIPStar.Connes.Accel
