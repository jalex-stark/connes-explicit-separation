import Connes.SquarePrecision
import Connes.FiniteSpec

/-! ENERGY §1. Orthogonal splitting of the entire squared loss of
a supported pair. No factor counting answers appears. -/
namespace MIPStar.Connes.Energy

open Matrix Finset AltPort Square
noncomputable section

variable {d k : ℕ}

theorem gram (T : Rect d k) : size T ^ 2 = (Tᴴ*T).trace.re := by
  rw [size,rectHSNorm_sq,rect_trace_gram_re,Nat.cast_one,div_one]

theorem rows (P : Obs d) (T : Rect d k) : size T ^ 2 = ∑ i, size (P.P i*T)^2 := by
  simp only [gram,conjTranspose_mul,P.ok.adj,Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (P.P _) (P.P _) T,P.ok.idem]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,
    P.ok.total,Matrix.one_mul]

theorem cols (Q : Obs k) (T : Rect d k) : size T ^ 2 = ∑ i, size (T*Q.P i)^2 := by
  have y := rows Q Tᴴ
  simp only [size,rectHSNorm_conjTranspose] at y
  rw [y]
  simp only [size,← rectHSNorm_conjTranspose 1 (T * Q.P _),conjTranspose_mul,Q.ok.adj]

theorem blocks (P : Obs d) (Q : Obs k) (T : Rect d k) :
    size T ^ 2 = ∑ i, ∑ j, size (P.P i*T*Q.P j)^2 := by
  rw [rows P]
  exact sum_congr rfl fun _ _ => cols Q _

variable {n m a b : ℕ} {X Y : Type} (s : FiniteSpec n m a b X Y)
  {p : Corr (Fin n) (Fin m) (Fin a) (Fin b)}

theorem charged (hp : p.IsProb) {x : X} {y : Y} (h : (x,y) ∈ s.pairs) :
    missProb s.played p (s.x x) (s.y y) ≤ s.pairs.length * (1-s.played.winProb p) := by
  have q : 0 < s.played.total := by
    rw [FiniteSpec.total]; exact_mod_cast List.length_pos_of_mem h
  have g := at_le (fun u v => mul_nonneg (s.played.μ_nonneg u v)
    (miss_nonneg hp u v (G := s.played))) (s.x x) (s.y y)
  rw [all_misses q.ne' hp,Game.μ,div_mul_eq_mul_div,div_le_iff₀ q,
    mul_comm _ s.played.total,s.total] at g
  exact (le_mul_of_one_le_left (miss_nonneg hp _ _) (s.one_le x y h)).trans g

theorem charge {w a : ℕ} (S : FiniteSpec n m 4 4 X Y) {q : Corr (Fin n) (Fin m) I I}
    (hp : q.IsProb) {x : X} {y : Y} (h : (x,y) ∈ S.pairs)
    (hw : S.pairs.length ≤ 2^w) (hl : 1-S.played.winProb q ≤ Crown.tiny (a*2+w)) :
    missProb S.played q (S.x x) (S.y y) ≤ Crown.tiny a ^ 2 := by
  apply (charged S hp h).trans
  rw [Crown.tiny_pow]
  apply le_trans _ (Crown.tiny_mul (m := w) (n := a*2+w) (by omega))
  exact mul_le_mul (by exact_mod_cast hw) hl
    (sub_nonneg.mpr (S.played.winProb_le_one hp)) (by positivity)

#print axioms blocks
#print axioms charge
end
end MIPStar.Connes.Energy
