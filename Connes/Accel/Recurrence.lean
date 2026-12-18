module

public import Connes.Accel.Advance

@[expose] public section
/-! Recurrence in the number of rounds. Each recut halves the
remaining shortfall, consumes 512 heat blocks and spends one binary
place in the simultaneous price estimates. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n i m k : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}

theorem rounds (h : Stage B n P Q (512*k) i (m+69+k) (m/2+12+k))
    (hn : n = 2^21) (hm : m ≤ 2000) (hk : k ≤ 10)
    (hi : m/2+40 ≤ i) (hu : i ≤ m+9) (hd : m+9 < i+2^k) :
    ∃ R, Stage B n P R 0 (m+9) (m+69) (m/2+12) := by
  induction k generalizing i Q with
  | zero =>
    rw [pow_zero] at hd
    have ke : i = m+9 := by omega
    subst i
    exact ⟨Q,h⟩
  | succ k ih =>
    rw [pow_succ] at hd
    rw [Nat.mul_succ,Nat.add_comm (512*k),← Nat.add_assoc,← Nat.add_assoc] at h
    let j := (i+m+10)/2
    obtain ⟨R,w⟩ := advance (j:=j) h hn hm hi hu (by omega) (by omega) (by unfold j; omega)
    exact ih w (by omega) (by unfold j; omega) (by unfold j; omega) (by unfold j; omega)

theorem adaptive_rounds
    (h : Stage B (2^21) P P (512*10) (m/2+40) (m+69+10) (m/2+12+10))
    (hl : 64 ≤ m) (hm : m ≤ 2000) :
    ∃ R, Stage B (2^21) P R 0 (m+9) (m+69) (m/2+12) :=
  rounds h rfl hm le_rfl le_rfl (by omega) (by norm_num; omega)

#print axioms rounds
#print axioms adaptive_rounds
end MIPStar.Connes.Accel
