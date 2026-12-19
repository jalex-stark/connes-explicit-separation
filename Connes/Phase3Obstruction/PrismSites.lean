import Connes.Phase3Obstruction.PrismShape

/-!
Six cells of the existing shear certificate already test the
commutations of the inverse letters with the inverse centers.
Use these cells at time zero of the current shear trajectory.
-/
namespace MIPStar.Connes.Phase3Obstruction.Prism
open AltPort Crown Weighted ConnesSeven Accel Hinge Finset
open RootSOS RootSOS.Witness
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 250000
set_option maxRecDepth 16000
variable {d : ℕ} {B : Base d} {X : CMatrix d} {q : ℝ}

def cell (p : Site) (i j : ℕ) : Prop :=
  cert.weight p.1 p.2 = 2745052 ∧ cert.product p.1 p.2 = [i,j] ∧
  walk (cert.product p.1 p.2) (cert.path p.1 p.2) (cert.count p.1 p.2) = [j,i]

instance (p : Site) (i j : ℕ) : Decidable (cell p i j) := by unfold cell; infer_instance

theorem endpoint (U : Fin 6 → UnitaryMatrix d) (p : Site) (i j : ℕ) (e : cell p i j) :
    endpoints U p = (letter U i*letter U j, letter U j*letter U i) := by
  unfold endpoints
  dsimp only
  rw [e.2.2,e.2.1,ev_cons,ev_single,ev_cons,ev_single]

theorem read (hp : 0 ≤ X) (hu : X ≤ 1) (hb : shearPrice B X ≤ 576*q^2)
    (p : Site) (i j : ℕ) (e : cell p i j) :
    let a := letter B.shears i
    let b := letter B.shears j
    hsNorm (act (a*b) X-act (b*a) X)^2 ≤ 1040000*q^2 := by
  have l := single_le_sum (f:=fun i => coef i * probe (endpoints B.shears i) X)
    (fun i _ => mul_nonneg (coef_pos i) (probe_pos _ hp)) (mem_univ p)
  rw [←toll_eq] at l
  change coef p * probe (endpoints B.shears p) X ≤ toll B.shears X at l
  rw [Accel.coef,e.1,Nat.cast_ofNat] at l
  change 1/2*toll B.shears X ≤ _ at hb
  have t := Positive.conjugation (endpoints B.shears p).1 (endpoints B.shears p).2 hp hu
  have r : hsNorm (act (endpoints B.shears p).1 X-act (endpoints B.shears p).2 X)^2 ≤ 1040000*q^2 := by
    unfold probe at l
    linarith only [l,t,hb,sq_nonneg q]
  rw [endpoint _ _ _ _ e] at r
  exact r

theorem sites (hp : 0 ≤ X) (hu : X ≤ 1) (hb : shearPrice B X ≤ 576*q^2) :
    let f (a b : UnitaryMatrix d) := hsNorm (act (a⁻¹*b⁻¹) X-act (b⁻¹*a⁻¹) X)^2 ≤ 1040000*q^2
    f B.t B.p ∧ f B.u B.p ∧ f B.u B.q ∧ f B.v B.q ∧
      f B.v (ck B.v B.t) ∧ f B.t (ck B.v B.t) := by
  have e := read hp hu hb
  refine ⟨e (0,7) 6 7 (by decide +kernel),?_,?_,?_,
    e (4,11) 10 11 (by decide +kernel),e (0,11) 6 11 (by decide +kernel)⟩
  · have t := e (1,9) 7 9 (by decide +kernel)
    dsimp only at t
    rwa [hsNorm_sub_comm] at t
  · have t := e (2,9) 8 9 (by decide +kernel)
    dsimp only at t
    rwa [hsNorm_sub_comm] at t
  · have t := e (2,10) 8 10 (by decide +kernel)
    dsimp only at t
    rwa [hsNorm_sub_comm] at t

#print axioms sites
end MIPStar.Connes.Phase3Obstruction.Prism
