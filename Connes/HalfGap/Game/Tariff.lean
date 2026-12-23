import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Covered
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.TwoImages
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! The excess at a pair is nonpositive on average over the entire coupling. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
local notation "RI" => BridgeWalsh.ip

/-- A price on changes before and after projection, with slope t. -/
structure Tariff where
  t : ℝ
  H : ℝ
  I : ℝ

structure Approved (r : Tariff) (tight : Bool) (s c σ k : ℝ) : Prop where
  shift : Shift r.t s σ
  nonneg : 0 ≤ k
  disp : 0 ≤ c
  scalar : if tight then Scalar r.t k c else Moving.Scalar r.t k c
  extra : tight = true → coefficient σ+s ≤ r.t*s
  full : tiltedH r.t k c s σ ≤ r.H
  part : r.t-k ≤ r.I
variable {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} {price : K → Penalty} (S : Exposure G price ι κ)
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)}
variable {tight : Bool} {s c σ k : ℝ} {r : Tariff}
  (a : Approved r tight s c σ k)

def change (x : X) (y : Y) := N₂ (S.z x y-S.u x)+N₂ (S.z x y-S.v y)

def subcost (x : X) (y : Y) :=
  N₂ (S.both x y *ᵥ (S.z x y-S.u x))+N₂ (S.both x y *ᵥ (S.z x y-S.v y))

lemma change_nn (x : X) (y : Y) : 0 ≤ change S x y :=
  add_nonneg (sq_nonnegative _) (sq_nonnegative _)

lemma subcost_nn (x : X) (y : Y) : 0 ≤ subcost S x y :=
  add_nonneg (sq_nonnegative _) (sq_nonnegative _)

/-- The excess at a particular question pair. It can have either sign. -/
def excess (r : Tariff) (tight : Bool) (C : ι × κ → ℂ) (z : X × Y) :=
  remaining tight (left S (Draw.uniform X)) (right S (Draw.uniform Y)) S.z C r.t z -
    (r.H*change S z.1 z.2+r.I*subcost S z.1 z.2)

include a in
lemma Approved.choose :
    let L := left S p
    let R := right S q
    ∃ u v C, smooth σ L.M *ᵥ u = p.mean L.U ∧ smooth σ R.M *ᵥ v = q.mean R.U ∧
      permitted tight (smooth σ L.M) (smooth σ R.M) r.t k c
        (p.mean L.U) (q.mean R.U) u v C := by
  cases tight
  · exact Moving.local_feasible S a.shift.shift a.scalar
  · exact local_feasible S a.shift.shift a.scalar

include a in
theorem Approved.select (w : Coupled p q μ s) :
    ∃ C, μ.E (excess S r tight C) ≤ 0 ∧
      N₂ (C-p.center q S.u S.v) ≤ c*p.variation q S.u S.v (p.center q S.u S.v) := by
  obtain ⟨u,v,C,hu,hv,hC⟩ := a.choose (p:=p) (q:=q) S
  have f (x y) : Moving.joint (left S p) (right S q) x y *ᵥ S.z x y = S.z x y := by
    rw [product_eq]
    exact S.fix_z ..
  have he := movement a.shift (opposite S p q) w f hu hv hC a.nonneg a.disp a.extra
  refine ⟨C,?_,he.2⟩
  rw [show excess S r tight C = (fun z =>
    remaining tight (left S p) (right S q) S.z C r.t z -
      (r.H*change S z.1 z.2+r.I*subcost S z.1 z.2)) from rfl,μ.sub,sub_nonpos]
  refine he.1.trans ?_
  simp only [d,dIn,← μ.scale,← μ.add]
  apply μ.mono
  intro z
  rw [Moving.inside,product_eq]
  exact add_le_add (mul_le_mul_of_nonneg_right a.full (change_nn S _ _))
    (mul_le_mul_of_nonneg_right a.part (subcost_nn S _ _))
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Use the same change, loss and comparison for the two center prices. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
local notation "RI" => BridgeWalsh.ip

def Tariff.first (r : Tariff) := 2*r.t/(2*r.t-1)

def Tariff.second (r : Tariff) := (r.t-1)*r.t/(2*r.t-1)
variable {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} {price : K → Penalty} (S : Exposure G price ι κ)
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)}
variable (x : X) (y : Y) (J : Op (ι × κ))
local notation "Lx" => left S (Draw.uniform X)
local notation "Ry" => right S (Draw.uniform Y)
local notation "Zxy" => S.z x y
local notation "Pv" => Lens.cut (S.P x) ⊗ₖ (1 : Op κ)
local notation "Qv" => (1 : Op ι) ⊗ₖ Lens.cut (S.Q y)

/-- Whether rejection on the comparison is supported on verifier failure. -/
structure Checks (tight : Bool) : Prop where
  proj : Test tight Pv Qv J
  loss : N₂ (J *ᵥ Zxy) ≤ Signal.loss S x y

def recoil := J *ᵥ two S.z x y Lx Ry

def earned := N₂ (J *ᵥ Zxy)-RI (J *ᵥ Zxy) (recoil S x y J)
variable {S x y J} {tight : Bool} (h : Checks S x y J tight)

lemma Checks.exposed : Moving.joint Lx Ry x y *ᵥ Zxy = Zxy := by
  rw [product_eq]
  exact S.fix_z ..
include h

lemma Checks.transfer {r : Tariff} (ht : 1 < r.t) (C : ι × κ → ℂ) :
    N₂ (J *ᵥ C) ≤ excess S r tight C (x,y) + (r.H*change S x y+r.I*subcost S x y) +
      r.first*earned S x y J - r.second*N₂ (recoil S x y J) := by
  unfold excess
  rw [sub_add_cancel]
  exact move_point S.z x y (opposite S _ _) h.proj (Checks.exposed (S:=S) (x:=x) (y:=y)) ht C

lemma Checks.stack {a : ℝ} (ha : 0 ≤ a) :
    let U := S.u x
    let V := S.v y
    let B := N₂ ((1-J) *ᵥ (U-V)) + N₂ (J *ᵥ U) + N₂ (J *ᵥ V)
    B/2+a/2*N₂ (U-V) ≤ (1+a)/2*(change S x y+subcost S x y) +
      earned S x y J-(1+2*a)/4*N₂ (recoil S x y J) := by
  have e := h.proj.stack_point (Checks.exposed (S:=S) (x:=x) (y:=y))
    (S.fix_u x) (S.fix_v y) ha
  unfold subcost
  rw [← product_eq S (Draw.uniform X) (Draw.uniform Y)]
  exact e

theorem Checks.shield {a δ T k : ℝ} (ha : 0 ≤ a) (hd : 1 < δ) (det : 0 < δ*(δ-1)-a^2)
    (pay : Funds price a δ T) (fee : 1+δ/(δ*(δ-1)-a^2) ≤ T*k) :
    N₂ (Qv *ᵥ (J *ᵥ S.u x))+a*N₂ (Qv *ᵥ (S.u x-S.v y)) ≤ T*localBill k S x y := by
  have e := h.proj.shield_point (Checks.exposed (S:=S) (x:=x) (y:=y))
    (S.fix_u x) (S.fix_v y) ha hd det
  have g : a*change S x y+δ*subcost S x y ≤ T*S.D x y :=
    pay.use (S.cost x y) (change_nn S x y)
  unfold subcost at g
  rw [← product_eq S (Draw.uniform X) (Draw.uniform Y)] at g
  have f := mul_le_mul fee h.loss (sq_nonnegative _)
    ((show 0 ≤ 1+δ/(δ*(δ-1)-a^2) by have hd' := zero_lt_one.trans hd; positivity).trans fee)
  unfold localBill
  dsimp only at e
  unfold change Moving.joint left right at g
  linarith only [e,g,f]
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Finish the mixed displacement alone, including the zero projector for the pilot. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
local notation "RI" => BridgeWalsh.ip

lemma finish_square {ι : Type} [Fintype ι] (v z : ι → ℂ)
    {A C : ℝ} (h : 0 < C) :
    A*(N₂ z-RI z v)-C*N₂ v ≤ (A+A^2/(4*C))*N₂ z := by
  have e := sq_nonnegative (A • z+(2*C) • v)
  rw [sq_plus,sq_scale,sq_scale,ip_smul_l,ip_smul_r] at e
  field_simp
  linarith only [e]

lemma separate_square (r : Tariff) (h : 1 < r.t) :
    0 < r.second ∧ r.first+r.first^2/(4*r.second) = 1+1/(r.t-1) := by
  have ht := zero_lt_one.trans h
  have hr := sub_pos.mpr h
  have hu : 0 < 2*r.t-1 := by linarith
  unfold Tariff.first Tariff.second
  refine ⟨by positivity,?_⟩
  field_simp
  ring
variable {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} {price : K → Penalty} (S : Exposure G price ι κ)
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)}
variable (x : X) (y : Y) (J : Op (ι × κ))
local notation "Lx" => left S (Draw.uniform X)
local notation "Ry" => right S (Draw.uniform Y)
local notation "Zxy" => S.z x y
local notation "Pv" => Lens.cut (S.P x) ⊗ₖ (1 : Op κ)
local notation "Qv" => (1 : Op ι) ⊗ₖ Lens.cut (S.Q y)
variable {S x y J} {tight : Bool} (h : Checks S x y J tight) {r : Tariff} {T k : ℝ}

include h in
lemma Checks.simple (ht : 1 < r.t) (f : Funds price r.H r.I T)
    (g : 1+1/(r.t-1) ≤ T*k) (C : ι × κ → ℂ) :
    N₂ (J *ᵥ C) ≤ excess S r tight C (x,y)+T*localBill k S x y := by
  have u := h.transfer ht C
  have b : r.H*change S x y+r.I*subcost S x y ≤ T*S.D x y :=
    f.use (S.cost x y) (change_nn S x y)
  obtain ⟨hc,he⟩ := separate_square r ht
  have a := finish_square (A:=r.first) (recoil S x y J) (J *ᵥ Zxy) hc
  rw [he] at a
  have c := mul_le_mul g h.loss (sq_nonnegative _)
    ((show 0 ≤ 1+1/(r.t-1) by have h' := sub_pos.mpr ht; positivity).trans g)
  unfold earned at u
  unfold localBill
  linarith only [u,b,a,c]

lemma pilot (S : Exposure G price ι κ) (x : X) (y : Y)
    (ht : 1 < r.t) (f : Funds price r.H r.I T) (C : ι × κ → ℂ) :
    0 ≤ excess S r true C (x,y)+T*S.D x y := by
  have hz : Checks S x y 0 true := by
    refine ⟨⟨(left S (Draw.uniform X)).orth x,(right S (Draw.uniform Y)).orth y,
      opposite S (Draw.uniform X) (Draw.uniform Y) x y,
      ⟨by simp,by simp⟩,by simp,by simp,by simp⟩,?_⟩
    simp only [zero_mulVec,BridgeJoin.sq,star_zero,zero_dotProduct,Complex.zero_re]
    exact event_nn ..
  have b : r.H*change S x y+r.I*subcost S x y ≤ T*S.D x y :=
    f.use (S.cost x y) (change_nn S x y)
  have u := hz.transfer ht C
  simp only [earned,recoil,zero_mulVec,BridgeJoin.sq,BridgeWalsh.ip,star_zero,
    zero_dotProduct,Complex.zero_re,sub_zero,mul_zero,add_zero] at u
  exact u.trans (add_le_add_right b _)
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Combine the P prices before completing the common square. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
local notation "RI" => BridgeWalsh.ip

/-- Center, line and full-question prices for the last comparison. -/
structure Rates where
  D : Tariff
  P : Tariff
  σ : ℝ
  k : ℝ
  ρ : ℝ
  l : ℝ
  TD : ℝ
  cp : ℝ
  ce : ℝ
  cx : ℝ
  b : ℝ
  H : ℝ
  I : ℝ
  T : ℝ
  a : ℝ
  δ : ℝ
  A : ℝ

namespace Rates
variable {K : Type} (r : Rates) (d : HalfGap.Column) (n : Invoice)

def first := d.cm*W.wp*r.D.first+r.cp*r.P.first+r.cx

def second := d.cm*W.wp*r.D.second+r.cp*r.P.second+r.cx*((1+2*r.b)/4)

def common := d.cm*W.wp*r.D.H+r.cp*r.P.H+r.cx*((1+r.b)/2)

def inner := d.cm*W.wp*r.D.I+r.cp*r.P.I+r.cx*((1+r.b)/2)

structure Valid (price : K → Penalty) : Prop where
  mixed : Approved r.D true W.s₁ (d.M-1) r.σ r.k
  lines : Approved r.P false W.s₀ 0 r.ρ r.l
  cm : 0 ≤ d.cm
  cp : 0 ≤ r.cp
  ce : 0 ≤ r.ce
  cx : 0 < r.cx
  b : 0 < r.b
  enough : 1 ≤ r.TD
  kpos : 0 < n.k
  base : Funds price r.D.H r.D.I r.TD
  alone : 1+1/(r.D.t-1) ≤ r.TD*n.k
  together : Funds price r.H r.I r.T
  full : r.common d ≤ r.H
  inside : r.inner d ≤ r.I
  pos : 0 < r.second d
  combined : r.first d+(r.first d)^2/(4*r.second d) ≤ r.T*n.k
  cap : 0 ≤ r.T
  line : r.T+r.ce*W.wp*r.TD ≤ n.p
  batch : (d.cm+r.ce)*W.wj*r.TD ≤ n.j
  pilot : (d.cm+r.ce)*W.wi*r.TD ≤ n.i
  a : 0 < r.a
  tilt : 1 < r.δ
  det : 0 < r.δ*(r.δ-1)-r.a^2
  shield : Funds price r.a r.δ r.A
  paid : 1+r.δ/(r.δ*(r.δ-1)-r.a^2) ≤ r.A*n.ka
  fullpos : 0 < n.ka
  paypos : 0 < n.a
  pricepos : 0 < r.A
end Rates
variable {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} {price : K → Penalty} (S : Exposure G price ι κ)
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)}
variable (x : X) (y : Y) (J : Op (ι × κ))
local notation "Lx" => left S (Draw.uniform X)
local notation "Ry" => right S (Draw.uniform Y)
local notation "Zxy" => S.z x y
local notation "Pv" => Lens.cut (S.P x) ⊗ₖ (1 : Op κ)
local notation "Qv" => (1 : Op ι) ⊗ₖ Lens.cut (S.Q y)

def depth (r : Rates) :=
  let U := S.u x
  let V := S.v y
  (N₂ ((1-J) *ᵥ (U-V))+N₂ (J *ᵥ U)+N₂ (J *ᵥ V))/2+r.b/2*N₂ (U-V)
variable {r : Rates} {d : HalfGap.Column} {n : Invoice}
  {S x y J} (h : Checks S x y J true) (v : r.Valid d n price)

include h in
lemma Checks.loose : Checks S x y J false := by
  have a := h.proj
  exact ⟨⟨a.left,a.right,a.both,a.cut,a.pc,a.qc,by simp⟩,h.loss⟩

include v h in
lemma Checks.common (C m : ι × κ → ℂ) :
    d.cm*W.wp*N₂ (J *ᵥ C)+r.cp*N₂ (J *ᵥ m)+r.cx*depth S x y J r ≤
      d.cm*W.wp*excess S r.D true C (x,y)+r.cp*excess S r.P false m (x,y)+
        (r.common d*change S x y+r.inner d*subcost S x y)+
        (r.first d*earned S x y J-r.second d*N₂ (recoil S x y J)) := by
  have a := mul_le_mul_of_nonneg_left (h.transfer v.mixed.shift.slope C)
    (mul_nonneg v.cm W.mixWeights.1.le)
  have b := mul_le_mul_of_nonneg_left (h.loose.transfer v.lines.shift.slope m) v.cp
  have c := mul_le_mul_of_nonneg_left (h.stack v.b.le) v.cx.le
  dsimp only [depth,Rates.first,Rates.second,Rates.common,Rates.inner] at c ⊢
  linarith only [a,b,c]

include v h in
theorem Checks.paid (C m : ι × κ → ℂ) :
    d.cm*W.wp*N₂ (J *ᵥ C)+r.cp*N₂ (J *ᵥ m)+r.cx*depth S x y J r ≤
      d.cm*W.wp*excess S r.D true C (x,y)+r.cp*excess S r.P false m (x,y)+
        r.T*localBill n.k S x y := by
  have a := finish_square (A:=r.first d) (recoil S x y J) (J *ᵥ Zxy) v.pos
  have c := mul_le_mul v.combined h.loss (sq_nonnegative _)
    (mul_nonneg v.cap v.kpos.le)
  have b : r.H*change S x y+r.I*subcost S x y ≤ r.T*S.D x y :=
    v.together.use (S.cost x y) (change_nn S x y)
  have p := (add_le_add (mul_le_mul_of_nonneg_right v.full (change_nn S x y))
    (mul_le_mul_of_nonneg_right v.inside (subcost_nn S x y))).trans b
  refine (h.common v C m).trans ?_
  unfold earned localBill
  linarith only [p,a,c]

end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Assign one report off each image while preserving all joint masses. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
open Connes.Dinur.BridgePath
variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (P : Lens A ι) (Q : Lens B κ)

lemma complement : Orth (1-P.cut) := by
  refine ⟨by rw [conjTranspose_sub,conjTranspose_one,P.hermitian],?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,P.twice,sub_self,sub_zero]

omit [DecidableEq ι] in
lemma positive {H : Op ι} (e : Orth H) : 0 ≤ H := by
  have f := (posSemidef_conjTranspose_mul_self H).nonneg
  rwa [e.star,e.sq] at f

lemma piece (a : A) : Orth (P.E a*P.cut) :=
  Orth.joint ⟨proj_star _ _,P.proj _⟩ ⟨P.hermitian,P.twice⟩ (P.commute a).symm

lemma edge (a : A) : (1-P.cut)*(P.E a*P.cut) = 0 := by
  rw [Matrix.sub_mul,Matrix.one_mul,← Matrix.mul_assoc,P.commute,
    Matrix.mul_assoc,P.twice,sub_self]

lemma edge' (a : A) : P.E a*P.cut*(1-P.cut) = 0 := by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,P.twice,sub_self]
variable [DecidableEq A] [DecidableEq B]

/-- Assign the whole exterior subspace to one prescribed report. -/
def reset (a : A) : Lens A ι where
  E u := P.E u*P.cut+if u=a then 1-P.cut else 0
  pos u := add_nonneg (positive (piece P u)) (by
    split
    · exact positive (complement P)
    · exact le_rfl)
  sum := by
    rw [sum_add_distrib,sum_ite_eq' univ a,if_pos (mem_univ _),← Matrix.sum_mul,
      P.sum,Matrix.one_mul,add_sub_cancel]
  proj u := by
    by_cases h : u = a
    · simp only [if_pos h,Matrix.add_mul,Matrix.mul_add,(piece P u).sq,edge,edge',
        (complement P).sq,zero_add,add_zero]
    · simp only [if_neg h,add_zero,(piece P u).sq]
  cut := P.cut
  hermitian := P.hermitian
  twice := P.twice
  commute u := by
    rw [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,P.commute]
    split <;> simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,
      Matrix.mul_zero,Matrix.zero_mul]

lemma same_cut (a u : A) : (reset P a).E u*P.cut = P.E u*P.cut := by
  simp only [reset,Matrix.add_mul,Matrix.mul_assoc,P.twice]
  split <;> simp only [Matrix.sub_mul,Matrix.one_mul,P.twice,sub_self,Matrix.zero_mul,add_zero]

lemma off_cut {u a : A} (h : u ≠ a) : (reset P a).E u*(1-P.cut) = 0 := by
  simp only [reset,if_neg h,add_zero,edge']

lemma same_pair (a u : A) (b v : B) (z : ι × κ → ℂ) (h : (P.cut ⊗ₖ Q.cut) *ᵥ z = z) :
    pair z ((reset P a).E u) ((reset Q b).E v) = pair z (P.E u) (Q.E v) := by
  have e : (((reset P a).E u) ⊗ₖ ((reset Q b).E v)) *ᵥ z =
      (P.E u ⊗ₖ Q.E v) *ᵥ z := by
    rw [← h,mulVec_mulVec,mulVec_mulVec,← mul_kronecker_mul,← mul_kronecker_mul,
      same_cut,same_cut]
  unfold pair
  rw [e]
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! The common exterior disappears when the two prescribed reports agree. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq A] [DecidableEq B]
  (P : Lens A ι) (Q : Lens B κ) (a : A) (b : B) (f : A → B → Bool)

lemma double_off (hf : f a b = false) :
    losing (reset P a) (reset Q b) f*((1-P.cut) ⊗ₖ (1-Q.cut)) = 0 := by
  unfold losing select
  rw [Matrix.sum_mul]
  refine sum_eq_zero fun i _ => ?_
  split
  next h =>
    change (_ ⊗ₖ _)*(_ ⊗ₖ _) = _
    rw [← mul_kronecker_mul]
    by_cases e : i.1 = a
    · have ne : i.2 ≠ b := by
        intro g
        change f i.1 i.2 = true at h
        rw [e,g,hf] at h
        contradiction
      rw [off_cut Q ne]
      simp
    · rw [off_cut P e]
      simp
  next => exact Matrix.zero_mul _

lemma compatible (tight : Bool) (hf : tight = true → f a b = false) :
    Test tight (P.cut ⊗ₖ (1 : Op κ)) ((1 : Op ι) ⊗ₖ Q.cut)
      (losing (reset P a) (reset Q b) f) := by
  refine ⟨Orth.tensor ⟨P.hermitian,P.twice⟩ Orth.identity,
    Orth.tensor Orth.identity ⟨Q.hermitian,Q.twice⟩,?_,losing_orth ..,
    ScalePrice.left_cut_comm (reset P a) (reset Q b) f,
    ScalePrice.right_cut_comm (reset P a) (reset Q b) f,?_⟩
  · simp only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  intro e C
  have h : (1-P.cut) ⊗ₖ (1-Q.cut) =
      1-P.cut ⊗ₖ (1 : Op κ) - ((1 : Op ι) ⊗ₖ Q.cut-
        (P.cut ⊗ₖ (1 : Op κ))*((1 : Op ι) ⊗ₖ Q.cut)) := by
    simp only [tensor_sub_r,tensor_sub_l,one_kronecker_one,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
  have g := double_off P Q a b f (hf e)
  have k := congrArg (fun M : Op (ι × κ) => M *ᵥ C) g
  simp only [← mulVec_mulVec,zero_mulVec,h,sub_mulVec,one_mulVec] at k ⊢
  exact k
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Replace off-image reports without changing verifier loss or any displacement. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
variable {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} {price : K → Penalty} (S : Exposure G price ι κ)
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)}
variable [DecidableEq A] [DecidableEq B] (a : X → A) (b : Y → B)

def revise : Exposure G price ι κ where
  P x := reset (S.P x) (a x)
  Q y := reset (S.Q y) (b y)
  z := S.z
  u := S.u
  v := S.v
  D := S.D
  fix_z := S.fix_z
  fix_u := S.fix_u
  fix_v := S.fix_v
  norm_u := S.norm_u
  norm_v := S.norm_v
  cost := S.cost

theorem unchanged : Signal.loss (revise S a b) = Signal.loss S := by
  funext x y
  unfold Signal.loss event
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  change (if reject G x y u v then pair (S.z x y) ((reset (S.P x) (a x)).E u)
    ((reset (S.Q y) (b y)).E v) else 0) = _
  rw [same_pair _ _ _ _ _ _ _ (S.fix_z x y)]

def outputMiss {L : Type} [DecidableEq L] (x : X) (y : Y) (f : A → L) (g : B → L) :=
  losing (S.P x) (S.Q y) (fun u v => decide (f u ≠ g v))

structure Neutral : Prop where
  check : ∀ {L : Type} [DecidableEq L] (x : X) (y : Y) (f : A → L) (g : B → L)
    (tight : Bool), (tight = true → f (a x) = g (b y)) →
    (∀ u v, G.V x y u v = true → f u = g v) → Checks S x y (outputMiss S x y f g) tight

theorem revised : Neutral (revise S a b) a b := by
  constructor
  intro L _ x y f g tight ht he
  refine ⟨compatible (S.P x) (S.Q y) (a x) (b y) _ tight (fun e => ?_),?_⟩
  · simp [ht e]
  · exact ScalePrice.restrict_event (good:=G.V x y) _ _ _
      (fun u v h => by simp [he u v h]) _

end MIPStar.GapFormal.HalfGap.Exterior
end
