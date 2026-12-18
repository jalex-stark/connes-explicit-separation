module

public import Connes.CrestDelta
public import Connes.Dilate.Reindex

@[expose] public section
/-! An independent lamp rotation can be closed on three copies.
A cyclic block lift preserves products and controls the ordinary
Frobenius norm of each family of residuals. -/
namespace MIPStar.Connes.Narrow

open Square ThomGame.Analysis Matrix Dilate
noncomputable section

abbrev Phase := Fin 3
abbrev triple (d : ℕ) := Fintype.card (Phase × Fin d)
variable {d k l : ℕ} {η : ℝ} {Z : Rect d k}

def array (r : Phase) (f : Phase → Rect d k) :
    Matrix (Phase × Fin d) (Phase × Fin k) ℂ :=
  Matrix.of fun i j => if i.1+r = j.1 then f i.1 i.2 j.2 else 0

def turn (r : Phase) (f : Phase → Rect d k) : Rect (triple d) (triple k) :=
  asFin (array r f)

theorem turn_mul (r s : Phase) (f : Phase → Rect d k) (g : Phase → Rect k l) :
    turn r f * turn s g = turn (r+s) (fun i => f i * g (i+r)) := by
  rw [turn,turn,turn,asFin_mul]
  congr 1
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [array,of_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (i+r)]
  · by_cases h : i+(r+s) = j <;> simp [add_assoc,h]
  · intro z _ h
    simp [Ne.symm h]
  · simp

theorem turn_star (r : Phase) (f : Phase → Rect d k) :
    (turn r f)ᴴ = turn (-r) (fun i => (f (i + -r))ᴴ) := by
  rw [turn,turn,asFin,conjTranspose_reindex,asFin]
  congr 1
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : j+r=i
  · subst i
    simp [array]
  · have hn : i + -r ≠ j := by
      intro e
      subst j
      simp at h
    simp [array,h,hn]

theorem turn_one : turn 0 (fun _ => (1 : M d)) = 1 := by
  have h : array 0 (fun _ => (1 : M d)) = 1 := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [array,Matrix.one_apply,Prod.mk.injEq,ite_and]
  rw [turn,h]
  exact map_one (reindexAlgEquiv ℂ ℂ (Fintype.equivFin (Phase × Fin d)))

theorem turn_sub (r : Phase) (f g : Phase → Rect d k) :
    turn r f - turn r g = turn r (fun i => f i - g i) := by
  ext i j
  simp only [turn,asFin,reindex_apply,submatrix_apply,array,of_apply,Matrix.sub_apply]
  split <;> simp

theorem turn_size (r : Phase) (f : Phase → Rect d k) :
    size (turn r f)^2 = ∑ i, size (f i)^2 := by
  rw [size,turn,asFin_norm]
  simp only [size,rectHSNorm_sq,Nat.cast_one,div_one,Fintype.sum_prod_type,
    array,of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (i+r)]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem turn_le (r : Phase) {f : Phase → Rect d k} (p : 0 ≤ η)
    (h : ∀ i, size (f i) ≤ η) : size (turn r f) ≤ 2*η := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [turn_size]
  apply (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (h i) 2).trans
  simp only [Finset.sum_const,Finset.card_univ,Phase,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith [sq_nonneg η]

def state (Z : Rect d k) := turn 0 (fun _ => Z)

theorem state_ge (Z : Rect d k) : size Z ≤ size (state Z) := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
  rw [state,turn_size]
  simpa using Finset.single_le_sum (s:=Finset.univ) (f:=fun _ : Phase => size Z ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)

/-- A unitary on the cyclic shift by r with a separate unitary on each block. -/
def pulse (r : Phase) (f : Phase → U d) : U (triple d) := by
  refine ⟨turn r (fun i => (f i).val), ?_, ?_⟩
  · change (turn r (fun i => (f i).val))ᴴ * _ = _
    rw [turn_star,turn_mul,neg_add_cancel]
    convert turn_one (d:=d) using 2
    exact funext fun i => (f (i + -r)).property.1
  · change _ * (turn r (fun i => (f i).val))ᴴ = _
    rw [turn_star,turn_mul,add_neg_cancel]
    convert turn_one (d:=d) using 2
    funext i
    simpa only [add_neg_cancel_right] using! (f i).property.2

theorem pulse_mul (r s : Phase) (f g : Phase → U d) :
    pulse r f * pulse s g = pulse (r+s) (fun i => f i * g (i+r)) := by
  apply Subtype.ext
  exact turn_mul r s (fun i => (f i).val) (fun i => (g i).val)

theorem pulse_inv (r : Phase) (f : Phase → U d) :
    (pulse r f)⁻¹ = pulse (-r) (fun i => (f (i + -r))⁻¹) := by
  apply Subtype.ext
  exact turn_star r (fun i => (f i).val)

theorem pulse_one : pulse 0 (fun _ => (1 : U d)) = 1 := Subtype.ext turn_one

theorem pulse_neg_one : pulse 0 (fun _ => (-1 : U d)) = -1 := by
  apply Subtype.ext
  have e := turn_sub 0 (fun _ => (0 : M d)) (fun _ => (1 : M d))
  rw [turn_one] at e
  have z : turn 0 (fun _ => (0 : M d)) = 0 := by
    ext i j
    simp [turn,asFin,reindex_apply,array]
  rw [z,zero_sub] at e
  simp only [zero_sub] at e
  exact e.symm

theorem pulse_step {r : Phase} {f : Phase → U d} {g : Phase → U k}
    (p : 0 ≤ η) (h : ∀ i, Step η Z Z (f i) (g i)) :
    Step (2*η) (state Z) (state Z) (pulse r f) (pulse r g) := by
  change size (turn r (fun i => (f i).val) * turn 0 (fun _ => Z) -
    turn 0 (fun _ => Z) * turn r (fun i => (g i).val)) ≤ _
  rw [turn_mul,turn_mul,add_zero,zero_add,turn_sub]
  simp only [add_zero]
  exact turn_le r p h

theorem pulse_at {f g : Phase → U d} (p : 0 ≤ η)
    (h : ∀ i, AtVec Z η (f i) (g i)) :
    AtVec (state Z) (2*η) (pulse 0 f) (pulse 0 g) := by
  change size (turn 0 (fun i => (f i).val) * turn 0 (fun _ => Z) -
    turn 0 (fun i => (g i).val) * turn 0 (fun _ => Z)) ≤ _
  rw [turn_mul,turn_mul,add_zero,turn_sub]
  exact turn_le 0 p h

#print axioms pulse_step
#print axioms pulse_at
#print axioms state_ge

end
end MIPStar.Connes.Narrow
