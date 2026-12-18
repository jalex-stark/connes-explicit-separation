module

public import Connes.CrownGrid

@[expose] public section
/-! FINITE2 §2. The two conditional expectations meet at squared angle 1/19.
The identity follows by a linear change of the central coordinate in a finite sum. -/

namespace MIPStar.Connes.Crown.Grid

open Finset
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem affine (f : F → E) (a k : F) (ha : a ≠ 0) :
    avg (fun j => f (k+a*j)) = avg f := by
  exact avg_equiv ((Equiv.mulLeft₀ a ha).trans (Equiv.addLeft k)) f

theorem collapse (f : F → F → E) (i k : F) :
    avg (fun l => avg (fun j => f l (k+(i-l)*j))) =
    (1/19 : ℝ) • (f i k - avg (f i)) + avg (fun l => avg (f l)) := by
  rw [← sub_eq_iff_eq_add, ← avg_sub, avg]
  rw [sum_eq_single i]
  · simp only [sub_self, zero_mul, add_zero, avg_const]
  · intro l _ h
    rw [affine _ _ _ (sub_ne_zero.mpr (Ne.symm h)), sub_self]
  · exact fun h => False.elim (h (mem_univ i))

/-- Average in the order j, k, i. -/
def total (f : Array19 E) := avg fun i => avg fun k => avg fun j => f i j k

def plain (x : E) : Array19 E := fun _ _ _ => x

theorem PQP (f : Array19 E) :
    Q (P (Q f)) = (1/19 : ℝ) • (Q f - Z (Q f)) + plain (total f) := by
  funext i j k
  simp only [Q_eval, P_eval, Z_eval, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, plain]
  rw [avg_comm (fun a l => avg fun b => f l b (k+(i-l)*a))]
  exact collapse (fun i k => avg fun j => f i j k) i k

theorem zero_center (f : Array19 E) : total (f - plain (total f)) = 0 := by
  have h : total (f - plain (total f)) = total f - total f := by
    change (avg fun i => avg fun k => avg fun j => f i j k - total f) = _
    simp only [avg_sub, avg_const]
    rfl
  rw [h, sub_self]

/-- The exact regular action estimate used before approximate transport.
The left hand side is the positive energy, with no hypothesis on x. -/
theorem array_gap (b : Form E) (f : Array19 E) :
    49/64 * (dot3 b).dot f (f-P f+(f-Q f)) ≤
    (dot3 b).dot (f-P f+(f-Q f)) (f-P f+(f-Q f)) := by
  apply Form.pair_gap (P_proj b) (Q_proj b) (Z_proj b) f (plain (total f))
  · funext i j k
    rw [P_eval]
    exact avg_const _
  · funext i j k
    rw [Q_eval]
    exact avg_const _
  · rw [PQP, zero_center, show plain (0 : E) = 0 from rfl, add_zero]

#print axioms array_gap

end
end MIPStar.Connes.Crown.Grid
