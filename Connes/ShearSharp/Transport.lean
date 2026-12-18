module

public import Connes.RootSOS.Unsigned

@[expose] public section
/-! KAZHDAN §2. The certificate only needs the values of the original
coefficient on products of the form a⁻¹b for basis words a and b. The
weighted transport argument can use any Lipschitz extension of these
values to the group. -/

namespace MIPStar.Connes.ShearSharp

open RootSOS RootSOS.Witness

theorem read_length (n v : ℕ) : (readWord v n).length ≤ n := by
  induction n generalizing v with
  | zero => simp [readWord]
  | succ n ih =>
    rw [readWord]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

theorem basis_length (i : ℕ) : (cert.basis i).length ≤ 2 := by
  change (readWord _ 2).length ≤ 2
  exact read_length 2 _

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] {B : Form V}

/-- A coefficient agreeing on the radius-four words suffices. No bound
on the intermediate word lengths in the rewrite paths is needed. -/
theorem orbit_extension (u : Fin 6 → G) (D : Cost G) {δ K : ℝ}
    (hu : AllTriples (Laws (D.Near δ)) u)
    (hb : Positive B) (v : G → V)
    (hv : ∀ a b, B (v a) (v b) = B (v 1) (v (a⁻¹ * b)))
    (f : G → ℝ) (hk : 0 ≤ K)
    (hf : ∀ a b, |f a - f b| ≤ K * D.dist a b)
    (he : ∀ w : Word, w.length ≤ 4 → f (ev u w) = B (v 1) (v (ev u w))) :
    269/1000 * movement B u v ≤
      B (lap u v) (lap u v) + (27857137/31250) * (K * δ) := by
  have h : cert.Rows := rowsChecked
  have hp := orbit_bound u hb v hv
  have ht := h.transport_weighted D u (unsigned_charged u D hu) f hk hf
  have hm (i j : Idx) :
      f ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j)) =
        B (v 1) (v ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j))) := by
    rw [← ev_rev, ← ev_append]
    apply he
    rw [List.length_append, rev, List.length_map, List.length_reverse]
    exact Nat.add_le_add (basis_length _) (basis_length _)
  rw [unsignedChecked] at ht
  simp_rw [hm] at ht
  linarith only [hp, ht]

#print axioms basis_length
#print axioms orbit_extension

end MIPStar.Connes.ShearSharp
