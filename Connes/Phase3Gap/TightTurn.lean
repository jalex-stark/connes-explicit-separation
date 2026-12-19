import Connes.Weft.Derive
import Connes.Phase3Small.BitLift

/-! A commutator via two errors of bit intertwining. The right measurements
commute. Each of the two maps X ↦ pX - Xq is contractive for rectangular
Hilbert–Schmidt norm. This keeps the four rejected pairs in each direction
in a square sum and avoids estimating the four right answers separately. -/
namespace MIPStar.Connes.Phase3Gap.Tight
open Square Matrix AltPort Finset Weft
open Mux (Meter coarse_sq)
open Win (sign)
noncomputable section
set_option maxHeartbeats 900000
variable {d k : ℕ} {T : Rect d k} {P R : Obs d} {Q : Obs k} {ε : ℝ}

def meter (P : Obs d) : Meter I d :=
  ⟨P.P,P.ok.adj,P.ok.idem,P.ok.orth,P.ok.total⟩

def slim (P : Obs d) (j : J) : Meter Bool d := (meter P).post (fun a => sign a j)

theorem slim_proj (P : Obs d) (j : J) (p : Bool) :
    (slim P j).P p = part P j p := by
  rw [Weft.expand,Finset.sum_filter]
  rfl

theorem block {j : J} (v w : Bool) (e : v ≠ w)
    (h : ∀ a q, sign a j ≠ sign q j → 32*size (P.P a*T*Q.P q) ≤ ε) :
    size ((slim P j).P v*T*(slim Q j).P w)^2 ≤ (ε/16)^2 := by
  have card (b : Bool) : (univ.filter (fun a => sign a j = b)).card = 2 :=
    (show ∀ j b, (univ.filter (fun a => sign a j = b)).card = 2 by decide) j b
  rw [slim,slim,coarse_sq]
  refine le_trans (sum_le_sum (g:=fun a => if sign a j = v then 2*(ε/32)^2 else 0) ?_) ?_
  · intro a _
    by_cases z : sign a j = v
    · simp only [z,if_true,true_and]
      rw [← Finset.sum_filter]
      refine le_trans (sum_le_sum (g:=fun _ => (ε/32)^2) ?_) ?_
      · intro b hb
        have f := h a b (by rwa [z,(mem_filter.mp hb).2])
        apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
        change size (P.P a*T*Q.P b) ≤ ε/32
        linarith only [f]
      · rw [sum_const,card,nsmul_eq_mul,Nat.cast_ofNat]
    · simp [z]
  · rw [← Finset.sum_filter,sum_const,card,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

theorem mirror {j : J} (p : Bool) (pos : 0 ≤ ε)
    (h : ∀ a q, sign a j ≠ sign q j → 32*size (P.P a*T*Q.P q) ≤ ε) :
    size (part P j p*T - T*part Q j p) ≤ 3*ε/32 := by
  rw [← slim_proj,← slim_proj]
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [split_norm]
  have u := block p (!p) (by cases p <;> decide) h
  have v := block (!p) p (by cases p <;> decide) h
  linarith only [u,v,sq_nonneg ε]

theorem move (P : Obs d) (Q : Obs k) (j : J) (p : Bool) (X : Rect d k) :
    size (part P j p * X - X * part Q j p) ≤ size X := by
  rw [← slim_proj,← slim_proj]
  exact Phase3Small.bit_le _ _ _ _

theorem change_order {i j : J} (pos : 0 ≤ ε)
    (u : ∀ a b, sign a i ≠ sign b i → 32*size (P.P a*T*Q.P b) ≤ ε)
    (v : ∀ a b, sign a j ≠ sign b j → 32*size (R.P a*T*Q.P b) ≤ ε)
    (p q : Bool) :
    Square.Close (3*ε/16) (part R j q * part P i p * T) (part P i p * part R j q * T) := by
  let X := part P i p*T - T*part Q i p
  let Y := part R j q*T - T*part Q j q
  have eq : part R j q * part P i p * T - part P i p * part R j q * T =
      (part R j q*X - X*part Q j q) - (part P i p*Y - Y*part Q i p) := by
    simp only [X,Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    rw [part_comm Q i j p q]
    abel
  rw [Square.Close,eq]
  apply le_trans (Square.size_sub_le _ _)
  exact (add_le_add ((move R Q j q _).trans (mirror p pos u))
    ((move P Q i p _).trans (mirror q pos v))).trans (le_of_eq (by ring))

#print axioms mirror
#print axioms change_order
end
end MIPStar.Connes.Phase3Gap.Tight
