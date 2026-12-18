module

public import Connes.ATCutTwirl.Bicommutant

@[expose] public section
/-!
# Distance to a commutant as an averaged commutator

The mean squared commutator with the unitaries of a finite frame
is twice the squared distance to the commutant. The commutator with
any one contraction of the algebra is at most twice that mean.
-/
namespace MIPStar.Connes.ATCutTwirl
open Matrix Microstate ConnesALT ConnesRound Block Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {A : Alg d} {x y u v : M d}

theorem subtract (x y : M d) : q (x-y) = q x + q y - 2 * Block.ip x y := by
  rw [←ip_self,ip_sub,ip_comm (x-y),ip_comm (x-y),ip_sub,ip_sub,ip_self,ip_self,ip_comm y x]
  ring

theorem flip (x y : M d) : q (x-y) = q (y-x) := by
  rw [subtract,subtract,ip_comm,add_comm]

theorem shift (x : M d) (hu : u ∈ unitary (M d)) :
    q (x*u-u*x) = 2*q x - 2*Block.ip x (conjBy u x) := by
  have he : (x-conjBy u x)*u = x*u-u*x := by
    rw [conjBy_apply,Matrix.sub_mul,Matrix.mul_assoc (u*x),unit_L hu,Matrix.mul_one]
  rw [←he,q_unit_right hu,subtract,conjBy_apply,uconj_q hu,two_mul,two_mul]

theorem transpose (x y : M d) (hv : v ∈ unitary (M d)) :
    q (conjBy v x * y - y * conjBy v x) =
      q (x * conjBy vᴴ y - conjBy vᴴ y * x) := by
  have he : conjBy vᴴ (conjBy v x) = x := by
    rw [←conjBy_comp,unit_L hv,conjBy_apply,conjTranspose_one,one_mul,mul_one]
  have h := uconj_q (unit_adj hv) (conjBy v x * y - y * conjBy v x)
  change q (conjBy vᴴ _) = _ at h
  rw [←h,map_sub,←conjBy_mul (unit_adj hv),←conjBy_mul (unit_adj hv),he]

variable [NeZero d]

theorem average (F : Frame A) (x : M d) :
    (∑ i, F.w i * q (x * F.u i - F.u i * x)) = 2*q (x - E (complement A) x) := by
  have h : Block.ip x (F.twirl x) = q (E (complement A) x) := by
    change Block.ip x (F.twirl x) = q (E (StarSubalgebra.centralizer ℂ (A : Set (M d))) x)
    rw [F.twirl_eq,ip_comm,← E_pair _ (E_mem _ _),ip_self]
  simp only [shift x (F.unit _).2,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,
    F.total,one_mul,mul_left_comm (F.w _) (2:ℝ),←Finset.mul_sum,
    ←F.twirl_pair,h,E_pyth]

theorem all_le (F : Frame A) (hx : x ∈ A) (hn : ‖x‖ ≤ 1) (y : M d) :
    q (x*y-y*x) ≤ 2 * ∑ i, F.w i * q (y*F.u i-F.u i*y) := by
  rw [average]
  let z := y-E (complement A) y
  have he : x*z-z*x = x*y-y*x := by
    unfold z
    rw [Matrix.mul_sub,Matrix.sub_mul,comm A hx (E_mem _ _)]
    abel
  rw [←he]
  have h := hs_triangle (x*z) 0 (z*x)
  rw [sub_zero,zero_sub] at h
  have ht := pow_le_pow_left₀ (hs_nonneg _) h 2
  rw [hs_sq] at ht
  have hz : hs (-(z*x))^2 = q (z*x) := by
    rw [hs_sq,←zero_sub,flip,sub_zero]
  change _ ≤ 2 * (2 * q z)
  linarith only [ht,hz,hs_sq (x*z),q_mul_left hn z,q_mul_right z hn,
    sq_nonneg (hs (x*z)-hs (-(z*x)))]

end
end MIPStar.Connes.ATCutTwirl
