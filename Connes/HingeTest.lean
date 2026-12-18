module

public import Connes.Accel.Ledger
public import Connes.Accel.SumPath

@[expose] public section
/-! HINGE §2. Add the four translated heat starts to the observations
made at the block boundaries. They are needed for the second argument
of the positive form. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Weighted Finset Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d n k i : ℕ} {X D : CMatrix d} {B : Base d} {q : ℝ}

def out (B : Base d) (j : Fin 4) := (B.G (Fin.natAdd 5 j))⁻¹

def probeAt (B : Base d) (n i : ℕ) (j : Fin 4) (t : Fin (n+1)) : Chan d :=
  heat B.powers t.val * (act (out B j) * (Weighted.block B n ^ i))

theorem sound_act (x : UnitaryMatrix d) : Sound (act x) :=
  ⟨fun h => star_right_conjugate_nonneg h x.val,matrixUnitaryConjugation_one x,
    fun X => (act_norm x X).le⟩

variable [NeZero d]

theorem sound_probe (B : Base d) (n i : ℕ) (j : Fin 4) (t : Fin (n+1)) :
    Sound (probeAt B n i j t) :=
  (sound_heat B.powers t.val).mult ((sound_act _).mult ((sound_block _ _).pow _))

def Checks (B : Base d) (n k : ℕ) (q : ℝ) (X : CMatrix d) : Prop :=
  ∀ i : ℕ, i ≤ k → ∀ j, (∑ t, scoreAt B (probeAt B n i j t X)) ≤ q^2

omit [NeZero d] in
private theorem probe_add (B : Base d) (F : Chan d) (X Y : CMatrix d) :
    scoreAt B (F (X+Y)) = scoreAt B (F X) + scoreAt B (F Y) := by
  rw [map_add,scoreAt,scoreAt,scoreAt,map_add]

omit [NeZero d] in
private theorem probe_smul (B : Base d) (F : Chan d) (a : ℝ) (X : CMatrix d) :
    scoreAt B (F (a • X)) = a • scoreAt B (F X) := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul,scoreAt,scoreAt,map_smul]

def scan (B : Base d) (n k : ℕ) : CMatrix d →ₗ[ℝ] ℝ where
  toFun X := ∑ i : Fin (k+1), ∑ j, ∑ t, scoreAt B (probeAt B n i.val j t X)
  map_add' X Y := by simp only [probe_add,sum_add_distrib]
  map_smul' a X := by simp only [probe_smul,smul_sum,RingHom.id_apply]

omit [NeZero d] in
theorem scan_eq (B : Base d) (n k : ℕ) (X : CMatrix d) :
    scan B n k X = ∑ i : Fin (k+1), ∑ j, ∑ t, scoreAt B (probeAt B n i.val j t X) := rfl

theorem one_pos (B : Base d) (n i : ℕ) (j : Fin 4) (hp : 0 ≤ X) :
    0 ≤ ∑ t, scoreAt B (probeAt B n i j t X) :=
  sum_nonneg fun t _ => score_pos _ ((sound_probe _ _ _ _ t).pos hp)

theorem scan_pos (B : Base d) (n k : ℕ) (hp : 0 ≤ X) : 0 ≤ scan B n k X := by
  rw [scan_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => one_pos _ _ _ _ hp

theorem checks_of_scan (hp : 0 ≤ X) (h : scan B n k X ≤ q^2) : Checks B n k q X := by
  intro i hi j
  let f (v : Fin (k+1)) (a : Fin 4) := ∑ t, scoreAt B (probeAt B n v.val a t X)
  let u : Fin (k+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  rw [scan_eq] at h
  exact (single_le_sum (f:=f u) (fun a _ => one_pos _ _ _ a hp) (mem_univ j)).trans
    ((single_le_sum (f:=fun v => ∑ a, f v a)
      (fun _ _ => sum_nonneg fun a _ => one_pos _ _ _ a hp) (mem_univ u)).trans h)

#print axioms checks_of_scan
end
end MIPStar.Connes.Hinge
