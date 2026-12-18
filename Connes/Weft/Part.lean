module

public import Connes.Weft.Layout

@[expose] public section
/-! Spectral projections for a single bit. Two different bits specify the
entire answer. A sequence of the two readouts therefore defines four Kraus
operators even when the measurements do not commute on the whole space. -/
namespace MIPStar.Connes.Weft
open Square Matrix Finset
open Win (sign)
noncomputable section
variable {d : ℕ}

def part (P : Obs d) (j : J) (v : Bool) : M d := P.pick fun i => sign i j == v

theorem part_proj (P : Obs d) (j : J) (v : Bool) : IsStarProjection (part P j v) :=
  P.pick_proj _

theorem part_sum (P : Obs d) (j : J) : ∑ v, part P j v = 1 := by
  rw [Fintype.sum_bool]
  have h : (fun i : I => sign i j == false) = (fun i => !(sign i j == true)) := by
    funext i
    cases sign i j <;> rfl
  rw [part,part,h,P.pick_not]

theorem part_comm (P : Obs d) (j k : J) (v w : Bool) :
    part P j v * part P k w = part P k w * part P j v := by
  unfold part Obs.pick
  rw [P.eval_mul,P.eval_mul]
  congr 1
  funext i
  exact mul_comm _ _

def twoBits {j k : J} (e : j ≠ k) : I ≃ Bool × Bool :=
  Equiv.ofBijective (fun a => (sign a j,sign a k))
    ⟨fun {_ _} => (show ∀ i l : J, i ≠ l → ∀ a b : I,
        (sign a i,sign a l) = (sign b i,sign b l) → a = b by decide) j k e _ _,
      (show ∀ i l : J, i ≠ l → ∀ t : Bool × Bool,
        ∃ a : I, (sign a i,sign a l) = t by decide) j k e⟩

theorem sequential (P Q : Obs d) {j k : J} (h : j ≠ k) :
    ∑ a : I, (part Q k (sign a k) * part P j (sign a j))ᴴ *
      (part Q k (sign a k) * part P j (sign a j)) = 1 := by
  let f : Bool × Bool → M d := fun r =>
    (part Q k r.2 * part P j r.1)ᴴ * (part Q k r.2 * part P j r.1)
  change ∑ a : I, f (twoBits h a) = 1
  rw [(twoBits h).sum_comp f,Fintype.sum_prod_type,← part_sum P j]
  apply Finset.sum_congr rfl
  intro v _
  have A : (part P j v)ᴴ = part P j v := (part_proj _ _ _).2
  have B (w : Bool) : (part Q k w)ᴴ * part Q k w = part Q k w := by
    rw [show (part Q k w)ᴴ = part Q k w from (part_proj _ _ _).2]
    exact (part_proj _ _ _).1
  dsimp only [f]
  simp_rw [conjTranspose_mul,A,← Matrix.mul_assoc,
    Matrix.mul_assoc (part P j v) (part Q k _)ᴴ (part Q k _),B]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,part_sum,Matrix.mul_one]
  exact (part_proj _ _ _).1

#print axioms sequential
end
end MIPStar.Connes.Weft
