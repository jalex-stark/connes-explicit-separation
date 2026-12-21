import Connes.GapFormal.DualSpectrum

/-! Dinur/paper/costgrove.tex eq:larger. The two scalar branches
of m, with exact rational constants. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq

section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Larger of the two scalar retention branches. -/
def retention (z : ℝ) := max (51/100*(1/2+z^2)) (2-1/z)

variable {z : ℝ} (l : 1/2 ≤ z) (u : z ≤ 1)

include l u

/-- Retention dominates squared success on the dual spectrum. -/
lemma retain_lower : z^2 ≤ retention z := by
  unfold retention
  by_cases h : z ≤ 2/3
  · exact le_max_of_le_left (by nlinarith)
  refine le_max_of_le_right ?_
  rw [le_sub_comm,div_le_iff₀ (by linarith)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ z^2+z-1 by nlinarith)]

/-- Retention stays below the dual eigenvalue. -/
lemma retain_cap : retention z ≤ z := by
  apply max_le
  · nlinarith
  rw [sub_le_comm,le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (z-1)]

/-- Control the excess over squared success by the cubic term. -/
theorem retain_gap : retention z - z^2 ≤ 106/100 * (z^2*(1-z)) := by
  rw [sub_le_iff_le_add]
  apply max_le
  · have h : 0 ≤ -106*z^2+102*z+51 := by nlinarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr l) h]
  · rw [sub_le_comm,le_div_iff₀ (by linarith)]
    have h := mul_nonneg (pow_nonneg (sub_nonneg.mpr u) 3)
      (show 0 ≤ 1+z by linarith)
    nlinarith only [h,mul_nonneg (pow_nonneg (show 0 ≤ z by linarith) 3) (sub_nonneg.mpr u)]

omit l u in
/-- The residual branch is bounded by the reciprocal minus one. -/
lemma residual_cap : 1-retention z ≤ 1/z-1 := by
  linarith only [le_max_right (51/100*(1/2+z^2)) (2-1/z),
    show retention z = max (51/100*(1/2+z^2)) (2-1/z) from rfl]

end Grove
end

/-! Dinur/paper/costgrove.tex. Finite functional calculus on a
positive operator and eigenprojections replaced by arbitrary effects (sec:grove). -/
section
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open BridgeLift

variable {X : Op ι} (h : 0 ≤ X)

/-- Evaluate arbitrary real functions on the finite spectrum. -/
def fc : (ℝ → ℝ) →ₐ[ℝ] Op ι where
  toFun f := act h (f ∘ eig h)
  map_one' := map_one (act h)
  map_zero' := map_zero (act h)
  map_add' f g := map_add (act h) (f ∘ eig h) (g ∘ eig h)
  map_mul' f g := map_mul (act h) (f ∘ eig h) (g ∘ eig h)
  commutes' r := (act h).commutes r

/-- The identity function recovers the operator. -/
lemma fc_id : fc h id = X := act_eig h

/-- A real spectral function gives a Hermitian operator. -/
lemma fc_herm (f : ℝ → ℝ) : (fc h f)ᴴ = fc h f := act_hermitian h _

/-- Pointwise order on the spectrum implies operator order. -/
lemma fc_le {f g : ℝ → ℝ} (e : ∀ i, f (eig h i) ≤ g (eig h i)) :
    fc h f ≤ fc h g := act_mono h (show f ∘ eig h ≤ g ∘ eig h from e)

/-- Two functions of the same operator commute. -/
lemma fc_comm (f g : ℝ → ℝ) : Commute (fc h f) (fc h g) :=
  (Commute.all f g).map (fc h)

/-- A spectral function commutes with its argument. -/
lemma fc_comm_x (f : ℝ → ℝ) : Commute (fc h f) X := by
  have g := fc_comm h f id
  rw [fc_id] at g
  exact g

/-- A left eigenoperator evaluates a spectral function at its eigenvalue. -/
lemma fc_point (f : ℝ → ℝ) {Y : Op ι} {a : ℝ} (g : Y * X = a • Y) :
    Y * fc h f = f a • Y := by
  let d := fun x => (f x-f a)/(x-a)
  have e : f = f a • (1:ℝ → ℝ) + (id-a • (1:ℝ → ℝ))*d := by
    funext x
    change f x = f a * 1 + (x-a*1)*((f x-f a)/(x-a))
    by_cases k : x = a
    · simp [k]
    · rw [mul_one,mul_one,mul_div_cancel₀ _ (sub_ne_zero.mpr k)]; ring
  conv_lhs => rw [e]
  rw [map_add,map_mul,map_sub,map_smul,map_smul,map_one,fc_id,
    Matrix.mul_add,← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.mul_one,g,sub_self,Matrix.zero_mul,add_zero]

end Grove
end

/-! Split the functional
calculus by P and the fallback. Neither effect has to be projective. -/
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))

namespace Player

variable (m : Player S f)

/-- The fallback selects the value of a spectral function at one half. -/
lemma t0_fc (g : ℝ → ℝ) : m.T₀*fc m.Z_pos g = g (1/2) • m.T₀ :=
  fc_point _ _ m.fallback_action

/-- The same evaluation holds with the fallback on the right. -/
lemma fc_t0 (g : ℝ → ℝ) : fc m.Z_pos g*m.T₀ = g (1/2) • m.T₀ := by
  have e := congrArg Matrix.conjTranspose (m.t0_fc g)
  simpa only [conjTranspose_mul,fc_herm,m.t0_pos.posSemidef.isHermitian.eq,
    conjTranspose_smul,star_trivial] using e

/-- The full label effect commutes with functions of the dual. -/
lemma p_comm (g : ℝ → ℝ) : Commute m.P (fc m.Z_pos g) :=
  (Commute.one_left _).sub_left ((m.t0_fc g).trans (m.fc_t0 g).symm)

/-- Restrict a spectral function of the dual by the label effect. -/
def part (g : ℝ → ℝ) := m.P * fc m.Z_pos g

/-- Split a spectral function into its fallback and label parts. -/
lemma decomp (g : ℝ → ℝ) : g (1/2) • m.T₀ + m.part g = fc m.Z_pos g := by
  rw [part,P,Matrix.sub_mul,Matrix.one_mul,m.t0_fc,add_sub_cancel]

/-- The label part preserves order on the dual spectrum. -/
lemma part_le {g k : ℝ → ℝ} (e : ∀ z : ℝ, 1/2 ≤ z → z ≤ 1 → g z ≤ k z) :
    m.part g ≤ m.part k := by
  have h := ((m.p_comm k).sub_right (m.p_comm g)).mul_nonneg m.P_pos
    (sub_nonneg.mpr (fc_le _ fun i => e _ (m.eigen_lower i) (m.eigen_upper i)))
  rw [Matrix.mul_sub] at h
  exact sub_nonneg.mp h

/-- The label part of the dual square is success. -/
lemma part_good : m.part (id^2) = m.good := by
  have c : Commute m.P m.Z := by simpa only [fc_id] using m.p_comm id
  rw [part,map_pow,fc_id,pow_two,← Matrix.mul_assoc,c.eq,m.good_eq]

/-- Express the cubic success correction using the label part. -/
lemma part_H : m.part (id^2 * (1-id)) = m.good * m.H := by
  rw [← part_good,part,part,map_mul,map_sub,map_one,fc_id,← Matrix.mul_assoc]
  rfl

/-! Residual W and its
complement N on the same local space as the physical measurement. -/

/-- Apply the larger retention branch on the label part. -/
def N := m.part retention
/-- Residual complementary to the retained effect. -/
def W := 1-m.N

/-- The constant one gives the full label effect. -/
lemma part_one : m.part 1 = m.P := by rw [part,map_one,Matrix.mul_one]
/-- The label part preserves subtraction. -/
lemma part_sub (g k : ℝ → ℝ) : m.part (g-k) = m.part g - m.part k := by
  rw [part,part,part,map_sub,Matrix.mul_sub]
/-- The label part preserves addition. -/
lemma part_add (g k : ℝ → ℝ) : m.part (g+k) = m.part g + m.part k := by
  rw [part,part,part,map_add,Matrix.mul_add]
/-- The label part respects real scaling. -/
lemma part_scale (r : ℝ) (g : ℝ → ℝ) : m.part (r • g) = r • m.part g := by
  rw [part,part,map_smul,Matrix.mul_smul]

/-- Retention dominates physical success. -/
lemma good_N : m.good ≤ m.N := by
  rw [← m.part_good]
  exact m.part_le fun _ h k => retain_lower h k

/-- Retention is bounded by the total label effect. -/
lemma N_P : m.N ≤ m.P := by
  rw [← m.part_one]
  exact m.part_le fun _ h k => (retain_cap h k).trans k

/-- Retention is positive. -/
lemma N_pos : 0 ≤ m.N := m.good_pos.trans m.good_N
/-- The residual dominates the fallback. -/
lemma t0_W : m.T₀ ≤ m.W := by
  have e := sub_le_sub_left m.N_P 1
  rwa [P,sub_sub_cancel] at e

/-- The residual is positive. -/
lemma W_pos : 0 ≤ m.W := m.t0_pos.trans m.t0_W
/-- The residual is bounded by physical failure. -/
lemma W_failure : m.W ≤ m.failure := sub_le_sub_left m.good_N _
/-- The residual is at most the identity. -/
lemma W_le : m.W ≤ 1 := sub_le_self _ m.N_pos

/-- The squared label part is bounded by the label part of the square. -/
lemma part_square (g : ℝ → ℝ) : (m.part g)^2 ≤ m.part (g^2) := by
  have hp := sq_contr m.P_pos m.P_le
  have h := (((m.p_comm g).symm.pow_left 2).symm.sub_left
    ((m.p_comm g).pow_left 2 |>.pow_right 2)).mul_nonneg
    (sub_nonneg.mpr hp) (Channel.sq_pos (fc_herm m.Z_pos g))
  rw [Matrix.sub_mul,sub_nonneg] at h
  rw [part,part,map_pow,(m.p_comm g).mul_pow]
  exact h

/-- Squared retention is bounded by physical success. -/
theorem N_square : m.N^2 ≤ m.good := by
  rw [← m.part_good]
  refine (m.part_square _).trans (m.part_le fun z l u => ?_)
  exact pow_le_pow_left₀ ((sq_nonneg _).trans (retain_lower l u)) (retain_cap l u) 2

/-! Dinur/paper/costdecode.tex eq:stop and costgrove.tex eq:larger.
The auxiliary residual pays for physical failure up to the SH term. -/

/-- The cubic correction pays for the excess of physical failure over the residual. -/
theorem excess : m.failure-m.W ≤ (106/100:ℝ) • (m.good*m.H) := by
  have h : m.part (retention - id^2) ≤ m.part ((106/100:ℝ) • (id^2*(1-id))) :=
    m.part_le fun _ a b => retain_gap a b
  rw [part_sub,part_good,part_scale,part_H] at h
  rw [failure,W,sub_sub_sub_cancel_left]
  exact h

/-- Retain the lower bound supplied by the polynomial branch. -/
theorem retained : (51/100:ℝ) • ((1/2:ℝ) • m.P + m.good) ≤ m.N := by
  rw [← m.part_good,← m.part_one,← part_scale,← part_add,← part_scale]
  exact m.part_le fun z _ _ => by
    change 51/100*((1/2:ℝ)*1+z^2) ≤ retention z
    rw [mul_one]
    exact le_max_left _ _

/-- Restore a function equal to one at the fallback eigenvalue. -/
lemma separate (g : ℝ → ℝ) (k : g (1/2) = 1) :
    m.T₀ + m.part g = fc m.Z_pos g := by simpa only [k,one_smul] using m.decomp g

/-- Split the complement of the label part into fallback and remaining labels. -/
lemma unit_split (g : ℝ → ℝ) : 1 - m.part g = m.T₀ + m.part (1-g) := by
  rw [part_sub,part_one,P]
  abel

/-- Bound physical failure by twice the dual deficit. -/
theorem stop : m.failure ≤ (2:ℝ) • m.H := by
  have h : m.part (1-id^2) ≤ m.part ((2:ℝ) • (1-id)) := by
    apply m.part_le
    intro x _ _
    change 1-x^2 ≤ 2*(1-x)
    nlinarith [sq_nonneg (x-1)]
  rw [failure,← m.part_good,unit_split]
  refine (add_le_add_right h _).trans_eq ?_
  rw [m.separate _ (by norm_num),map_smul,map_sub,map_one,fc_id]
  rfl

/-- Reciprocal spectral function of the dual. -/
def invZ := fc m.Z_pos (fun x => 1/x)

/-- The residual is at most the inverse dual minus the identity. -/
lemma inverse_cap : m.W ≤ m.invZ - 1 := by
  let r := fun x : ℝ => 1/x
  have h : m.part (1-retention) ≤ m.part (r-1) :=
    m.part_le fun x _ _ => residual_cap (z:=x)
  rw [W,N,unit_split]
  refine (add_le_add_right h _).trans_eq ?_
  rw [m.separate _ (by norm_num [r]),map_sub,map_one]
  rfl

end Player
end Grove

end MIPStar.GapFormal.ScalePrice
