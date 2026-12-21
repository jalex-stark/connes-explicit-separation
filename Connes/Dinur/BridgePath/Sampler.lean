import Connes.Dinur.BridgePath.Labels
import Connes.Dinur.BridgePath.Normalize

/-! A law on 4K labels and one residual alphabet. The marginal mask identity
is an exact finite change of variables, also for lists with repetitions. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open Finset

private def av {A : Type} [Fintype A] (F : A → ℝ) := ∑ a, unif a * F a

private theorem unif_pair {A B : Type} [Fintype A] [Fintype B] (z : A × B) :
    unif z = unif z.1 * unif z.2 := by
  simp only [unif, Fintype.card_prod, Nat.cast_mul, mul_inv]

private theorem av_pair {A B : Type} [Fintype A] [Fintype B] (F : A × B → ℝ) :
    av F = av (fun a => av (fun b => F (a,b))) := by
  simp only [av, Fintype.sum_prod_type, unif_pair, mul_assoc, Finset.mul_sum]

private theorem av_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (F : B → ℝ) :
    av (fun a => F (e a)) = av F := by
  unfold av unif
  rw [Fintype.card_congr e]
  exact e.sum_comp (fun b => (Fintype.card B : ℝ)⁻¹ * F b)

private theorem av_comm {A B : Type} [Fintype A] [Fintype B] (F : A → B → ℝ) :
    av (fun a => av (F a)) = av (fun b => av (fun a => F a b)) := by
  simp only [av, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

abbrev Residual (U : Type) [Fintype U] := Fin (3 * Fintype.card U / 4)

variable {J U : Type} [Fintype U] [AddCommGroup U] {H : Twist U}

namespace Plane
variable {x y : U} (C : Plane H x y)

include C in
theorem residual_card : Fintype.card (Residual U) = Fintype.card (Kept H x y) := by
  rw [Fintype.card_fin, C.kept_card, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

include C in
theorem residual_size : 3 * Fintype.card U = 4 * Fintype.card (Residual U) := by
  rw [C.residual_card, C.kept_card]

include C in
theorem residual_nonempty : Nonempty (Residual U) := by
  apply Fintype.card_pos_iff.mp
  have h := C.residual_size
  have h' : 0 < Fintype.card U := Fintype.card_pos
  omega

def enumerate : Residual U ≃ Kept H x y := Fintype.equivOfCardEq C.residual_card

def points : Residual U ↪ U :=
  C.enumerate.toEmbedding.trans (Function.Embedding.subtype _)

def masks : Four × Residual U ≃ Four.NZ × U :=
  (Equiv.prodCongr (Equiv.refl Four) C.enumerate).trans C.reparam

private theorem average (F : U → U → ℝ) :
    av (fun t => av (fun r => F (C.left (C.points r)) (C.right t (C.points r)))) =
      av (fun w => (F x w + F y w + F (x+y) w)/3) := by
  let f : Four.NZ × U → ℝ := fun z => F (combine x y z.1.val) z.2
  calc
    _ = av (fun z => f (C.masks z)) := (av_pair (fun z => f (C.masks z))).symm
    _ = av f := av_equiv _ _
    _ = av (fun q : Four.NZ => av (fun w => F (combine x y q.val) w)) := av_pair f
    _ = av (fun w => av (fun q : Four.NZ => F (combine x y q.val) w)) :=
      av_comm (fun q : Four.NZ => fun w => F (combine x y q.val) w)
    _ = _ := by
      congr 1
      funext w
      have h := Four.sum_nz (fun a => F (combine x y a) w)
      simpa only [av, combine, Four.E, Four.F, Four.G, if_true, Bool.false_eq_true,
        if_false, zero_add, add_zero] using h

end Plane

/-- Each listed binary map has two independent columns. -/
def Source.Regular (D : Source J U) : Prop :=
  ∀ j, D.left j ≠ 0 ∧ D.right j ≠ 0 ∧ D.left j ≠ D.right j

structure Charts (D : Source J U) (H : Twist U) where
  plane : ∀ j, Plane H (D.left j) (D.right j)

namespace Charts
variable {D : Source J U}

def ofRegular (hinj : Function.Injective H.bit) (reg : D.Regular) : Charts D H where
  plane j := Classical.choice (Plane.exists_of_independent hinj (reg j).1
    (reg j).2.1 (reg j).2.2)

variable [Fintype J] [Nonempty J] (C : Charts D H)

def law : Law (J × Four) (Residual U) where
  π := unif
  μ _ := unif
  πnn := unif_nn
  μnn _ := unif_nn
  πsum := unif_total _
  μsum l := by
    haveI := (C.plane l.1).residual_nonempty
    exact unif_total _

theorem sample_eq (F : U → U → ℝ) :
    (∑ z : (J × Four) × Residual U, C.law.weight z *
      F ((C.plane z.1.1).left ((C.plane z.1.1).points z.2))
        ((C.plane z.1.1).right z.1.2 ((C.plane z.1.1).points z.2))) =
      ∑ w, unif w * ∑ u, D.p u * F u w := by
  let f : (J × Four) × Residual U → ℝ := fun z =>
    F ((C.plane z.1.1).left ((C.plane z.1.1).points z.2))
      ((C.plane z.1.1).right z.1.2 ((C.plane z.1.1).points z.2))
  calc
    _ = av f := by
      refine sum_congr rfl fun z _ => ?_
      rw [unif_pair]
      rfl
    _ = av (fun j => av (fun w =>
        (F (D.left j) w + F (D.right j) w + F (D.left j+D.right j) w)/3)) := by
      rw [av_pair f, av_pair]
      exact congrArg av (funext fun j => (C.plane j).average F)
    _ = av (fun w => av (fun j =>
        (F (D.left j) w + F (D.right j) w + F (D.left j+D.right j) w)/3)) :=
      av_comm (fun j w => (F (D.left j) w + F (D.right j) w + F (D.left j+D.right j) w)/3)
    _ = _ := by
      refine sum_congr rfl fun w _ => ?_
      rw [D.mean (fun u => F u w)]
      rfl

/-- A concrete instance of the classical hypotheses of the path bound.
The label count is 4 times the length of the list. -/
def geometry : Geometry C.law D H U where
  left l := (C.plane l.1).left
  right l := (C.plane l.1).right l.2
  symmetric l := (C.plane l.1).symmetric l.2
  embed l := (C.plane l.1).points
  size := (C.plane (Classical.arbitrary J)).residual_size.le
  residual _ := rfl
  law := C.sample_eq

end Charts
#print axioms Charts.sample_eq
#print axioms Charts.geometry
end MIPStar.Connes.Dinur.BridgePath
