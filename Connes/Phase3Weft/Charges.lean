import Connes.Phase3Weft.Scoring
import Connes.Phase3Weft.Recover

/-! Keep the actual loss paid by each question pair. The two pins used
to read a moved row occupy one new column. An original box is in a
different column, so these charges may be added before taking norms. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Crown AltPort Finset Matrix
open Win (sign)
open Phase3Gap.Tight (meter slim slim_proj move)
noncomputable section
variable {n m l t d k : ℕ} {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 1300000

theorem pair_le {α : Type} [Fintype α] [DecidableEq α] {x y : α}
    (h : x ≠ y) (f : α → ℝ) (pos : ∀ z, 0 ≤ f z) :
    f x+f y ≤ ∑ z, f z := by
  rw [← sum_pair h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => pos z)

section
variable {u : Play n m} {p : Corr (Fin n) (Fin m) I I}

def receipt (u : Play n m) (p : Corr (Fin n) (Fin m) I I) (x : Fin n) (y : Fin m) :=
  u.played.w x y * missProb u.played p x y

def charge (u : Play n m) (p : Corr (Fin n) (Fin m) I I) (y : Fin m) :=
  ∑ x, receipt u p x y

def bill (u : Play n m) (p : Corr (Fin n) (Fin m) I I) := ∑ y, charge u p y

theorem receipt_nonneg (u : Play n m) (hp : p.IsProb) (x : Fin n) (y : Fin m) :
    0 ≤ receipt u p x y := mul_nonneg (u.played.w_nonneg _ _) (miss_nonneg hp _ _)

theorem charge_nonneg (u : Play n m) (hp : p.IsProb) (y : Fin m) :
    0 ≤ charge u p y := sum_nonneg fun x _ => receipt_nonneg u hp x y

theorem bill_nonneg (u : Play n m) (hp : p.IsProb) :
    0 ≤ bill u p := sum_nonneg fun y _ => charge_nonneg u hp y

theorem receipt_le (hp : p.IsProb) {x : Fin n} {y : Fin m} (h : y ∈ u.choices x) :
    missProb u.played p x y ≤ receipt u p x y :=
  le_mul_of_one_le_left (miss_nonneg hp _ _) (u.unit_le _ _ h)

theorem charge_le (hp : p.IsProb) {x : Fin n} {y : Fin m} (h : y ∈ u.choices x) :
    missProb u.played p x y ≤ charge u p y :=
  (receipt_le hp h).trans (single_le_sum (f:=fun a => receipt u p a y)
    (fun z _ => receipt_nonneg u hp z y) (mem_univ x))

theorem bill_le (hp : p.IsProb) {x : Fin n} {y : Fin m} (h : y ∈ u.choices x) :
    missProb u.played p x y ≤ bill u p :=
  (charge_le hp h).trans (single_le_sum (f:=charge u p)
    (fun z _ => charge_nonneg u hp z) (mem_univ y))

theorem bill_eq (hp : p.IsProb) (h : 0 < u.samples.length) :
    bill u p = u.samples.length*(1-u.played.winProb p) := by
  have h0 : u.played.total ≠ 0 := by rw [u.total]; exact (Nat.cast_pos.mpr h).ne'
  rw [← all_misses h0 hp,← u.total,bill]
  unfold charge
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  rw [receipt,Game.μ,← mul_assoc,mul_div_cancel₀ _ h0]

end

theorem turn_energy {P R : Obs d} {Q : Obs k} {i j : J} {a b : ℝ}
    (h : size (part P i true*T - T*part Q i true)^2 ≤ a)
    (g : size (part R j true*T - T*part Q j true)^2 ≤ b) :
    size (comm P R i j T)^2 ≤ 2*(a+b) := by
  let X := part P i true*T - T*part Q i true
  let Y := part R j true*T - T*part Q j true
  have eq : comm P R i j T =
      (part R j true*X - X*part Q j true) - (part P i true*Y - Y*part Q i true) := by
    simp only [comm,delta,X,Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    rw [part_comm Q i j true true]
    abel
  rw [eq]
  apply le_trans (triangle _ _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add ((pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (move R Q j true X) 2).trans h)
    ((pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (move P Q i true Y) 2).trans g)

def Realizes {u : Play n m} (a : Weft.Trial u T ε) (p : Corr (Fin n) (Fin m) I I) : Prop :=
  ∀ x y i j, size ((a.P x).P i*T*(a.Q y).P j)^2 = p x y i j

theorem match_bit {u : Play n m} {a : Weft.Trial u T ε} {p : Corr (Fin n) (Fin m) I I}
    (hp : p.IsProb) (hr : Realizes a p) {x : Fin n} {y : Fin m} {i : J}
    (h : y ∈ u.choices x) (ok : ∀ v w, u.check x y v w = true → sign v i = sign w i) :
    size (part (a.P x) i true*T - T*part (a.Q y) i true)^2 ≤ receipt u p x y := by
  apply le_trans _ (receipt_le hp h)
  rw [← slim_proj,← slim_proj]
  exact Phase3Gap.parity_le (meter (a.P x)) (meter (a.Q y)) T
    (fun v => sign v i) (fun w => sign w i) true (hr x y)
    (fun v w z => ok v w ((u.win_iff x y v w).mp z).2)

theorem pin_cost {s : Layout n l t} {c : Board n m}
    {u : Weft.Trial (s.board c) T ε} {p : Corr (Fin l) (Fin (m+t)) I I}
    (hp : p.IsProb) (hr : Realizes u p) (i : Fin t) :
    let f := (s.moved i).first
    let z := (s.moved i).last
    size (comm (u.P f.index) (u.P z.index) f.axis z.axis T)^2
      ≤ 2*charge (s.board c) p (Fin.natAdd m i) := by
  dsimp only
  by_cases same : (s.moved i).first.index = (s.moved i).last.index
  · rw [same,comm,delta,part_comm,sub_self,size,rectHSNorm_zero]
    have w := charge_nonneg (s.board c) hp (Fin.natAdd m i)
    linarith only [w]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pair_le same (fun x => receipt (s.board c) p x (Fin.natAdd m i))
      (fun x => receipt_nonneg (s.board c) hp x _)) (by norm_num : (0:ℝ) ≤ 2))
  refine turn_energy (Q:=u.Q (Fin.natAdd m i)) ?_ ?_
  · apply match_bit hp hr (s.used c _ i (by simp [Layout.uses]))
    intro v w h
    rw [s.sent] at h
    simp only [MyRow.test,Face.test,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1 trivial
  · apply match_bit hp hr (s.used c _ i (by simp [Layout.uses]))
    intro v w h
    rw [s.sent] at h
    simp only [MyRow.test,Face.test,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2 trivial

#print axioms bill_eq
#print axioms pin_cost
end
end MIPStar.Connes.Phase3Weft
