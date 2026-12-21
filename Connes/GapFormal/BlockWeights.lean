import Connes.GapFormal.RampTriangle

/-! costblock.tex eq:embed and costramp.tex eq:bessel. Resolve either
operator into its eigenbasis, retaining indices even in repeated eigenspaces. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Block
open BridgeLift Ramp

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

section

/-- Indicator of a single eigenvector coordinate. -/
def coord (i j : ι) : ℝ := if i = j then 1 else 0

omit [Fintype ι] in
/-- Coordinate multiplication selects the corresponding scalar. -/
lemma on_coord (i : ι) (f : ι → ℝ) : coord i * f = f i • coord i := by
  ext j
  by_cases e : i = j <;> simp [coord,e]

/-- Spectral projections on individual coordinates. -/
def basis : Projectors ι ι where
  E i := act a (coord i)
  pos i := by
    rw [← map_zero (act a)]
    apply act_mono a
    intro j
    simp only [Pi.zero_apply,coord]
    split <;> norm_num
  sum := by
    rw [← map_sum,← map_one (act a)]
    congr 1
    ext i
    simp [Finset.sum_apply,coord]
  proj i := by
    rw [← map_mul,on_coord]
    simp [coord]

/-- Evaluate a spectral multiplier on an eigenprojection from the left. -/
lemma mul_act (i : ι) (f : ι → ℝ) :
    (basis a).E i * act a f = f i • (basis a).E i := by
  simp only [basis,← map_mul,on_coord,map_smul]

/-- Evaluate a spectral multiplier on an eigenprojection from the right. -/
lemma act_mul (i : ι) (f : ι → ℝ) :
    act a f * (basis a).E i = f i • (basis a).E i := by
  change act a f * act a (coord i) = _
  rw [← map_mul,mul_comm,map_mul]
  exact mul_act a i f

/-- Right multiplication by the operator selects the eigenvalue. -/
lemma mul_eig (i : ι) : (basis a).E i * X = eig a i • (basis a).E i := by
  simpa only [act_eig] using mul_act a i (eig a)

/-- Left multiplication by the operator selects the eigenvalue. -/
lemma eig_mul (i : ι) : X * (basis a).E i = eig a i • (basis a).E i := by
  simpa only [act_eig] using act_mul a i (eig a)

/-- Resolve a spectral multiplier as a weighted sum of eigenprojections. -/
lemma decompose (f : ι → ℝ) : (∑ i, f i • (basis a).E i) = act a f := by
  simp_rw [← mul_act a _ f,← Matrix.sum_mul,(basis a).sum,Matrix.one_mul]

end

/-! costramp.tex eq:bessel, entry calculations using spectral projections. -/
section
variable (T : Op ι) (i j : ι)

/-- Matrix block between two indexed eigenprojections. -/
def tile (i j : ι) := (basis a).E i * T * (basis b).E j

/-- The squared norms of the spectral blocks sum to the full squared norm. -/
lemma resolve : (∑ i, ∑ j, sqF (tile a b T i j)) = sqF T := by
  simp only [tile,resolve_r,resolve_l]

/-- Express a single block norm by a trace. -/
lemma tile_tr : sqF (tile a b T i j) =
    tr (Tᴴ * (basis a).E i * T * (basis b).E j) := by
  rw [tile,square_right (orth _ _),conjTranspose_mul,(orth (basis a) _).star,
    ← Matrix.mul_assoc,rotate _ ((basis a).E i)]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,(basis a).proj]
  rw [rotate _ Tᴴ]
  simp only [Matrix.mul_assoc]

/-- Compute a doubly weighted sum of block norms as a trace. -/
lemma weighted (f g : ι → ℝ) :
    (∑ i, ∑ j, f i*g j*sqF (tile a b T i j)) =
      tr (Tᴴ*act a f*T*act b g) := by
  rw [← decompose a f,← decompose b g]
  simp only [Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,tr_sum,
    tr_smul,tile_tr,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Spectral blocks preserve differences. -/
lemma tile_sub (U : Op ι) : tile a b (T-U) i j =
    tile a b T i j - tile a b U i j := by simp only [tile,Matrix.mul_sub,Matrix.sub_mul]

/-- An intertwining difference multiplies each block by an eigenvalue difference. -/
lemma tile_comm : tile a b (X*T-T*Y) i j =
    (eig a i - eig b j) • tile a b T i j := by
  rw [tile_sub]
  unfold tile
  rw [← Matrix.mul_assoc,mul_eig,Matrix.smul_mul,Matrix.smul_mul,← Matrix.mul_assoc _ T Y,
    Matrix.mul_assoc _ Y,eig_mul,Matrix.mul_smul,sub_smul]

end

/-! costramp.tex eq:rampdist. Common rule for two pinched matrices. -/
open Bill

variable {Q : Grid}

/-- All weights used in a spectral comparison are on the same grid. -/
structure Paired (Q : Grid) : Prop where
  lhs : Fits Q (eig a)
  rhs : Fits Q (eig b)
  cross : ∀ i j, Q.avg (fun u => cut (eig a i) u * cut (eig b j) u) =
    mixed (root (eig a i)) (root (eig b j))

/-- A shared spectral rule gives the required paired moments. -/
lemma paired {I : Type} {s : I → ℝ} (m : Fits Q s)
    (f g : ι → I) (l : ∀ i, s (f i) = eig a i) (r : ∀ j, s (g j) = eig b j) :
    Paired a b Q := by
  refine ⟨?_,?_,?_⟩
  · simpa only [l] using m.sub f
  · simpa only [r] using m.sub g
  · intro i j
    simpa only [l,r] using m.joint (f i) (g j)

/-- Normalized squared ramp distance between two eigenvalues. -/
def distance (x y : ℝ) := metric (root x) (root y)

/-- Compute the integrated scalar distance using the paired moments. -/
lemma scalar (k : Paired a b Q) (i j : ι) :
    Q.normInt (fun u => (cut (eig a i) u-cut (eig b j) u)^2) =
      distance (eig a i) (eig b j) := by
  unfold Grid.normInt distance metric
  have e (x y : ℝ) : (x-y)^2 = x*x+y*y-2*(x*y) := by ring
  simp_rw [e,Grid.sub,Grid.add,Grid.mul,k.lhs.joint,k.rhs.joint,k.cross]

/-- The ramp distance is bounded by the squared eigenvalue difference. -/
lemma lip {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) : distance x y ≤ (x-y)^2 := by
  simpa only [fifth p,fifth q] using (bounds (root_pos p) (root_pos q)).1

/-- Control the distance with the balanced weight from both eigenvalues. -/
lemma balanced {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) :
    2*(x^2+y^2)*distance x y ≤ (x^2-y^2)^2 := by
  simpa only [tenth p,tenth q] using (bounds (root_pos p) (root_pos q)).2

/-- Bound distance using the two separate squared eigenvalues. -/
lemma separate {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) : distance x y ≤ (x^2+y^2)/t := by
  simpa only [tenth p,tenth q] using Ramp.simple (root_pos p) (root_pos q)

end Block
end Grove
end MIPStar.GapFormal.ScalePrice
