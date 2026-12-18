module

public import Connes.TritAnswer
public import Connes.TritChoice

@[expose] public section
/-! TRIT §3. A binary answer agreeing with one of three alternatives
transports its projection across the state. The cost is three amplitudes. -/
namespace MIPStar.Connes.Trit

open Matrix Square Win
noncomputable section

variable {d k n m : ℕ} {δ : ℝ} {T : Rect d k} {c : Board n m}

theorem pick_other (U : M d) (p : K) : pick U (opp p) = 1 - pick U p := by
  fin_cases p
  · rfl
  · change U = 1-(1-U)
    abel

theorem compl {P : M d} {Q : M k} (g : Close δ (P*T) (T*Q)) :
    Close δ ((1-P)*T) (T*(1-Q)) := by
  rw [Close,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      sub_sub_sub_cancel_left]
  exact g.symm

theorem coincide (P : Obs d) (Q : Obs k) (i : J) (j : K)
    (h : ∀ a b, ¬ (b = j ↔ a = i) → size (face P a*T*reply Q b) ≤ δ) :
    Close (3*δ) (face P i*T) (T*reply Q j) := by
  have t (a : J) : Close δ (if a = i then face P a*T else 0) (face P a*T*reply Q j) := by
    by_cases e : a = i
    · have r := h a (opp j) (fun g => diff j (g.mpr e))
      rw [ite_eq_left e,Close]
      rw [reply,pick_other,Matrix.mul_sub,Matrix.mul_one] at r
      exact r
    · rw [ite_eq_right e]
      apply Close.symm
      rw [Close,sub_zero]
      exact h a j (fun g => e (g.mp rfl))
  have z := Close.sum t
  rw [← Matrix.sum_mul,← Matrix.sum_mul,total,Matrix.one_mul] at z
  simpa [Square.J] using z

/-- Rectangular model of a compressed strategy with small losing amplitudes. -/
structure Probe (c : Board n m) (T : Rect d k) (δ : ℝ) where
  P : A n m → Obs d
  Q : B m → Obs k
  pos : 0 ≤ δ
  bad : ∀ x y, (x,y) ∈ (spec c).pairs → ∀ a b, test c x y a b = false →
    size (face (P x) a*T*reply (Q y) b) ≤ δ

namespace Probe
variable (s : Probe c T δ)

def row (x : Fin n) (p : K) := s.P (mainQ x p)
def sh (y : Fin m) (p : K) := s.P (checkQ y p)
def tag (y : Fin m) (b : I) := yes (s.Q (individual y b))
def C (j : J) := yes (s.Q (selector j))
def ind (y : Fin m) (p i : K) := s.tag y (box (c.col y) p i)

theorem tag_proj (y : Fin m) (b : I) : IsStarProjection (s.tag y b) := yes_proj _
theorem C_proj (j : J) : IsStarProjection (s.C j) := yes_proj _

theorem read (y : Fin m) (p i : K) :
    Close (3*δ) (face (s.sh y p) (slot i)*T) (T*s.ind y p i) := by
  apply coincide _ _ _ 0
  intro a b t
  apply s.bad _ _ (has_indicator c y p i)
  have k := (shade_slot (c.col y) p (box (c.col y) p i) i).mpr rfl
  simp [test,checkQ,individual,side_box,k,t]

theorem select (y : Fin m) (p : K) :
    Close (3*δ) (active (s.sh y p)*T) (T*pick (s.C (c.color y)) p) := by
  have h : Close (3*δ) (face (s.sh y p) 2*T)
      (T*reply (s.Q (selector (c.color y))) (opp p)) := by
    apply coincide
    intro a b t
    apply s.bad _ _ (has_selector c y p)
    have f : ¬(b = p ↔ a ≠ 2) := by
      have e : b = opp p ↔ b ≠ p := (show ∀ b p : K, b = opp p ↔ b ≠ p by decide) b p
      rw [e] at t
      tauto
    simp [test,checkQ,selector,f]
  have g := compl h
  change Close _ ((1-(1-active (s.sh y p)))*T)
    (T*(1-pick (s.C (c.color y)) (opp p))) at g
  rw [pick_other,sub_sub_cancel,sub_sub_cancel] at g
  exact g

theorem sum_ind (y : Fin m) (p : K) :
    Close (9*δ) (T*s.ind y p 0+T*s.ind y p 1) (T*pick (s.C (c.color y)) p) := by
  have t := ((s.read y p 0).add (s.read y p 1)).symm
  rw [← Matrix.add_mul] at t
  exact (t.trans (s.select y p)).mono (by linarith)

theorem original {x : Fin n} {y : Fin m} {p : K} {b : I} {a : J}
    (u : y ∈ c.choices x) (e : extend c x p y b a = false) :
    size (face (s.row x p) a*T*s.tag y b) ≤ δ :=
  s.bad _ _ (has_original c u e) a 0 (by simp [test,mainQ,individual,e])

#print axioms read
#print axioms select
#print axioms sum_ind

end Probe
end
end MIPStar.Connes.Trit
