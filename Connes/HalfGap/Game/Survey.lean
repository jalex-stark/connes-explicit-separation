import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! The six experiments use uniform vertices and ordered edges of unequal colors. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
open ScalePrice (FiniteOdds LocalTests)
local notation "U" => Draw.uniform
variable {W : Type} [Fintype W] [Nonempty W] [Fintype F]

def sample (W : Type) [Fintype W] [Nonempty W] : Draw (Pair (Addr W)) :=
  ((edges W).product (U Weight)).map fun z => (z.1.1,z.1.2,z.2)

lemma sample_E (f : Pair (Addr W) → ℝ) :
    (sample W).E f =
      (edges W).E fun z => (U Weight).E fun k => f (z.1,z.2,k) := by
  rw [sample,Draw.map_E,Draw.product_E]

lemma sample_front (g : Addr W → ℝ) :
    (sample W).E (fun i => g (front i)) = (U (Addr W)).E g := by
  rw [sample_E]
  simp only [front,Draw.const]
  exact edges_left W g

lemma sample_back (f : Pair (Addr W) → ℝ) :
    (sample W).E (fun z => f (back z)) = (sample W).E f := by
  simp only [sample_E,back]
  exact edges_swap W (fun z => (U Weight).E fun k => f (z.1,z.2,k))

lemma sample_rat : FiniteOdds (sample W) :=
  ((edges_odds W).product (FiniteOdds.uniform _)).map _

namespace Protocol
variable [Fintype X] (e : Protocol X F)

/-- Line law from a uniformly selected point (sec:prices). -/
def usual := (Draw.uniform (Point F)).bind e.lines

/-- Two independently sampled lines through a common uniform point (sec:prices). -/
def together := (Draw.uniform (Point F)).bind fun z => (e.lines z).product (e.lines z)

/-- A batch paired with a line through a sampled slot (sec:prices). -/
def packed := (e.batches.product (Draw.uniform (Fin 12))).bind fun z =>
  (e.lines (e.atSlot z.1 z.2)).map fun w => (w,z.1)

/-- Attach the same address to each local line and batch experiment (sec:prices). -/
def localTests (i : X) : LocalTests (Prompt X F) where
  line := e.usual.map (line i)
  batch := e.batches.map (batch i)
  P := e.together.map fun z => (line i z.1,line i z.2)
  J := e.packed.map fun z => (line i z.1,batch i z.2)

def primary (i : Pair X) (r : Packet F) : Draw (Prompt X F) :=
  (U F).bind fun t => (e.lines (pointAt r.1 t)).map (line (front i))

theorem primary_E (i : Pair X) (f : Prompt X F → ℝ) :
    (data F).E (fun r => (e.primary i r).E f) = (e.localTests (front i)).line.E f := by
  simp only [data,primary,localTests,usual,Draw.product_E,Draw.bind_E,Draw.map_E,Draw.const]
  exact selector (fun z => (e.lines z).E fun w => f (line (front i) w))
variable (a : Protocol (Addr W) F)

def tape (W F : Type) [Fintype W] [Nonempty W] [Fintype F] [Nonempty F] :=
  (sample W).product (data F)

def stages := U (Fin 16)

def prev (i : Pair X) (r : Packet F) (j : Fin 16) : Prompt X F :=
  short i j (past j r.1)

def menu : Menu (Prompt (Addr W) F) where
  side
    | .line => (U (Addr W)).bind fun x => (a.localTests x).line
    | .batch => (U (Addr W)).bind fun x => (a.localTests x).batch
    | .full => (tape W F).map fun z => full z.1 z.2
    | .short => ((tape W F).product stages).map fun z => prev z.1.1 z.1.2 z.2
  P := (U (Addr W)).bind fun x => (a.localTests x).P
  J := (U (Addr W)).bind fun x => (a.localTests x).J
  I := (U (Addr W)).bind fun x => (a.localTests x).I
  A := (tape W F).bind fun z =>
    (a.primary z.1 z.2).map fun x => (x,full z.1 z.2)
  C := ((tape W F).product stages).map fun z =>
    (full z.1.1 z.1.2,prev z.1.1 z.1.2 z.2)
  B := ((sample W).product ((data F).product (data F))).map fun z =>
    (full (back z.1) z.2.2,full z.1 z.2.1)

theorem profile : a.menu.Profile kind := by
  intro i g
  cases i <;>
    simp only [menu,localTests,Draw.bind_E,Draw.map_E,Draw.product_E,Draw.const,line,batch,
      full,prev,short,kind,Menu.formats]
  simp only [stages,Draw.uniform,Draw.E,Fintype.card_fin,← mul_sum]
  norm_num
  ring
end Protocol
end MIPStar.GapFormal.HalfGap.Wire
end

/-! All prompt marginals and rationality obligations for the six experiments. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
open ScalePrice (FiniteOdds LocalTests fair_E)
local notation "U" => Draw.uniform

namespace Protocol
variable {W : Type} [Fintype W] [Nonempty W] [Fintype F] (a : Protocol (Addr W) F)

theorem valid (h : ∀ f, a.packed.E (fun z => f z.1) = a.usual.E f) : a.menu.Valid := by
  constructor
  · constructor <;> intro f <;>
      simp only [menu,localTests,Draw.map_E,Draw.bind_E,together,Draw.product_E,Draw.const,usual]
  · constructor
    · intro f
      simp only [menu,localTests,Draw.bind_E,Draw.map_E]
      exact Draw.cong _ fun i => h (fun v => f (line i v))
    · intro f
      simp only [menu,localTests,Draw.bind_E,Draw.map_E,packed,Draw.const,Draw.product_E]
  · constructor <;> intro f <;>
      simp only [menu,LocalTests.I,Draw.bind_E,Draw.product_E,Draw.const]
  · constructor
    · intro f
      simp only [menu,tape,Draw.bind_E,Draw.product_E,Draw.map_E,primary_E]
      exact sample_front (fun i => (a.localTests i).line.E f)
    · intro f
      simp only [menu,Draw.bind_E,Draw.map_E,Draw.const]
  · constructor <;> intro f <;>
      simp only [menu,Draw.map_E,Draw.product_E,Draw.const]
  · intro f
    rw [fair_E]
    simp only [menu,tape,Draw.map_E,Draw.product_E,Draw.const,Prod.swap]
    rw [sample_back (fun i => (data F).E fun r => f (full i r))]
    ring

theorem simple (l : ∀ z, FiniteOdds (a.lines z)) (b : FiniteOdds a.batches) :
    a.menu.Rational := by
  have u := FiniteOdds.uniform
  have p : FiniteOdds (data F) := (u _).product (u _)
  have t : FiniteOdds (tape W F) := sample_rat.product p
  have q : ∀ i, FiniteOdds (a.localTests i).batch := fun _ => b.map _
  have r : FiniteOdds stages := u _
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|_|_|_)
    · exact (u _).bind fun i => ((u _).bind l).map (line i)
    · exact (u _).bind q
    · exact t.map _
    · exact (t.product r).map _
  · exact (u _).bind fun _ =>
      ((u _).bind fun z => (l z).product (l z)).map _
  · exact (u _).bind fun _ =>
      ((b.product (u _)).bind fun z => (l (a.atSlot z.1 z.2)).map _).map _
  · exact (u _).bind fun i => (q i).product (q i)
  · exact t.bind fun _ => ((u _).bind fun _ => (l _).map _).map _
  · exact (t.product r).map _
  · exact (sample_rat.product (p.product p)).map _
end Protocol
end MIPStar.GapFormal.HalfGap.Wire
end

/-! Two distinct affine slots are uniform in dimension seventeen. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open ScalePrice.Wire (evalAt evaluate poly coeff_at poly_degree root_set uniform_prod uniform_equiv)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

/-- Origin and direction vectors of an unrestricted affine batch (sec:prices). -/
abbrev Coord (F : Type) := Point F × Point F
variable (s : Fin 12 ↪ F)

/-- Evaluate the affine pair at a designated slot parameter (sec:prices). -/
def slot (b : Coord F) (i : Fin 12) := b.1 + s i • b.2

/-- Recover the point in a visible batch at one of its twelve slots (sec:prices). -/
def member (b : Batch F) (i : Fin 12) := slot s (b.1,b.2.1) i

/-- The difference of two slots is their scalar separation times the direction (sec:prices). -/
lemma slot_sub (b : Coord F) (i j : Fin 12) :
    slot s b i-slot s b j = (s i-s j) • b.2 := by
  rw [sub_smul]
  simp only [slot,add_sub_add_left_eq_sub]

/-- Two distinct slot values determine the affine pair (sec:prices). -/
lemma slot_inj {i j : Fin 12} (h : i ≠ j) :
    Function.Injective (fun b => (slot s b i,slot s b j)) := by
  intro a b hab
  obtain ⟨u,v⟩ := Prod.mk.inj hab
  have e := congrArg₂ (· - ·) u v
  dsimp only at e
  rw [slot_sub,slot_sub] at e
  have m : a.2 = b.2 := by
    have z := congrArg (fun t : Point F => (s i-s j)⁻¹ • t) e
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr (s.injective.ne h))] using z
  unfold slot at u
  rw [m] at u
  exact Prod.ext (add_right_cancel u) m
variable [Fintype F]

/-- Any designated slot of a uniform affine pair is uniform (sec:prices). -/
theorem one (i : Fin 12) (g : Point F → ℝ) :
    (Draw.uniform (Coord F)).E (fun b => g (slot s b i)) = (Draw.uniform (Point F)).E g := by
  rw [uniform_prod,Draw.flip]
  exact (Draw.cong _ fun y => uniform_equiv (Equiv.addRight (s i • y)) g).trans (Draw.const ..)

/-- Any two distinct slots are jointly uniform (sec:prices). -/
theorem two {i j : Fin 12} (h : i ≠ j) (g : Coord F → ℝ) :
    (Draw.uniform (Coord F)).E (fun b => g (slot s b i,slot s b j)) =
      (Draw.uniform (Coord F)).E g := by
  exact uniform_equiv (Equiv.ofBijective (fun b => (slot s b i,slot s b j))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨slot_inj s h,rfl⟩)) g

/-- Append an independent key to a uniform origin and direction (sec:prices). -/
def bunch (F : Type) [Field F] [Fintype F] (p : Draw BatchKey) : Draw (Batch F) :=
  ((Draw.uniform (Coord F)).product p).map (fun b => (b.1.1,b.1.2,b.2))

/-- Evaluate the keyed batch law by sampling the affine pair and key separately (sec:prices). -/
lemma bunch_E (p : Draw BatchKey) (f : Batch F → ℝ) :
    (bunch F p).E f = (Draw.uniform (Coord F)).E (fun b => p.E fun k => f (b.1,b.2,k)) := by
  simp only [bunch,Draw.map_E,Draw.product_E]

end MIPStar.GapFormal.HalfGap.Curve
end

/-! Mix the line and batch marginals with Yew decoder prices and twelve-slot pilot. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400
set_option synthInstance.maxSize 4096
variable {J : Type} {price : J → Penalty} {k T : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open ScalePrice (LocalTests fair fair_E variance_pos)
variable {X : Type} [Fintype X]
namespace W

def P₀ : ℝ := 1136831981/99907813

def B₀ : ℝ := 13056889/1637833

def s₀ : ℝ := 16/262144

def s₁ : ℝ := 92195/100000000

/-- Squared P price across both orientations. -/
def wp := 2*P₀^2

/-- Squared J price across both orientations. -/
def wj := 2*B₀^2

/-- Weight of the pilot induced by the P and J prices. -/
def wi := B₀^4/(2*P₀^2)

/-- Combined weight of the two tests and the pilot. -/
def totalMix := wp+wj+wi

/-- The three positive mixed weights factor as the probabilities of two independent style choices. -/
theorem mixWeights : 0 < wp ∧ 0 < wj ∧ 0 < wi ∧ 0 < u ∧ u < 1 ∧
    wp = u^2*totalMix ∧ wj = 2*u*(1-u)*totalMix ∧ wi = (1-u)^2*totalMix := by
  norm_num [wp,wj,wi,P₀,B₀,totalMix,u]
end W

/-- Choose between two draws with the prescribed line share. -/
def blend (p q : Draw X) : Draw X where
  w x := W.u*p.w x+(1-W.u)*q.w x
  pos x := add_nonneg (mul_nonneg W.mixWeights.2.2.2.1.le (p.pos _))
    (mul_nonneg (sub_nonneg.mpr W.mixWeights.2.2.2.2.1.le) (q.pos _))
  total := by
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p.total,q.total]
    ring

/-- Expand the expectation under a two-draw mixture. -/
lemma blend_E (p q : Draw X) (f : X → ℝ) :
    (blend p q).E f = W.u*p.E f+(1-W.u)*q.E f := by
  simp only [Draw.E,blend,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

/-- The mixture variance dominates the weighted component variances. -/
lemma blend_variance (p q : Draw X) (f : X → ℝ) :
    W.u*Moving.variance p f+(1-W.u)*Moving.variance q f ≤ Moving.variance (blend p q) f := by
  have h := mul_nonneg (mul_nonneg W.mixWeights.2.2.2.1.le
    (sub_nonneg.mpr W.mixWeights.2.2.2.2.1.le)) (sq_nonneg (p.E f-q.E f))
  simp only [Moving.variance,blend_E]
  linarith only [h]

namespace W

/-- Correlation bound for a line paired with one twelve-slot batch. -/
def sj := √(s₀/12)

/-- Balancing ratio for the two directed covariance bounds. -/
def ratio := u*sj/s₁

/-- The line and batch correlation allowance is positive. -/
lemma sj_pos : 0 < sj := by unfold sj; norm_num [s₀]

/-- The mixed correlation allowance is positive. -/
lemma s₁_pos : 0 < s₁ := by norm_num [s₁]

/-- The covariance balancing ratio is positive. -/
lemma ratio_pos : 0 < ratio := div_pos (mul_pos mixWeights.2.2.2.1 sj_pos) s₁_pos

/-- The reciprocal-weighted cross term saturates the mixed correlation allowance. -/
theorem ratio_exact : u*sj*ratio⁻¹ = s₁ := by
  have h := (mul_pos mixWeights.2.2.2.1 sj_pos).ne'
  rw [ratio,inv_div,mul_div_cancel₀ _ h]

/-- The line and complementary cross terms fit the same allowance. -/
theorem ratio_bound : u*s₀+(1-u)*sj*ratio ≤ s₁ := by
  rw [ratio,← mul_div_assoc]
  have h : sj^2 = s₀/12 := sq_sqrt (by norm_num [s₀])
  apply le_of_mul_le_mul_right _ s₁_pos
  rw [add_mul,div_mul_cancel₀ _ s₁_pos.ne']
  rw [show (1-u)*sj*(u*sj)=(1-u)*u*sj^2 by ring,h]
  norm_num [u,s₀,s₁]
end W

namespace Pool
variable (d : LocalTests X)

/-- One marginal draw of a line or a batch. -/
def side := blend d.line d.batch

/-- Joint sampler for the four ordered combinations of prompt styles. -/
def pairs := blend (blend d.P d.J) (blend (d.J.map Prod.swap) d.I)

/-- Required marginals and covariance bounds for the line and batch tests. -/
structure Valid : Prop where
  lines : Coupled d.line d.line d.P W.s₀
  batches : Coupled d.line d.batch d.J W.sj

/-- Group both mixed orientations under the fair law. -/
lemma pairs_E (f : X × X → ℝ) :
    ((pairs d)).E f = W.u^2*d.P.E f+2*W.u*(1-W.u)*(fair d.J).E f+(1-W.u)^2*d.I.E f := by
  simp only [pairs,blend_E,Draw.map_E,fair_E]
  ring

/-- Identify the scaled mixture weights with the physical P, J and I prices. -/
lemma priced (f : X × X → ℝ) :
    W.totalMix*(pairs d).E f = W.wp*d.P.E f+W.wj*(fair d.J).E f+W.wi*d.I.E f := by
  obtain ⟨_,_,_,_,_,hp,hj,hi⟩ := W.mixWeights
  rw [pairs_E,hp,hj,hi]
  ring
end Pool
end MIPStar.GapFormal.HalfGap
end

/-! Maximal correlation at the new mixing ratio. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400
set_option synthInstance.maxSize 4096
variable {J : Type} {price : J → Penalty} {k T : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open ScalePrice (LocalTests variance_pos)

namespace Pool
variable {X : Type} [Fintype X] {d : LocalTests X}
open W

/-- Bound the three covariance contributions by the weighted variances (sec:moving). -/
private lemma weighted {a b c d x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 2*|x| ≤ s₀*(a+b))
    (hj : 2*|y| ≤ sj*(W.ratio*a+W.ratio⁻¹*d))
    (hk : 2*|z| ≤ sj*(W.ratio⁻¹*c+W.ratio*b)) :
    2*|u^2*x+u*(1-u)*y+u*(1-u)*z| ≤
      s₁*(u*a+(1-u)*c+(u*b+(1-u)*d)) := by
  have h := mixWeights.2.2.2.1.le
  have hu := sub_nonneg.mpr mixWeights.2.2.2.2.1.le
  have hv := mul_nonneg h hu
  have hx := (abs_add_le (u^2*x+u*(1-u)*y) (u*(1-u)*z)).trans
    (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul (u^2),abs_mul (u*(1-u)) y,abs_mul (u*(1-u)) z,
    abs_of_nonneg hv,abs_of_nonneg (sq_nonneg u)] at hx
  have he := mul_le_mul_of_nonneg_right W.ratio_bound (mul_nonneg h (add_nonneg ha hb))
  have he' := congrArg (fun r => r*((1-u)*(c+d))) W.ratio_exact
  linarith only [hx,he,he',mul_le_mul_of_nonneg_left hp (sq_nonneg u),
    mul_le_mul_of_nonneg_left hj hv,mul_le_mul_of_nonneg_left hk hv]

/-- Difference between a coupled product expectation and the product of its marginal means
(sec:moving). -/
def gapAt (p q : Draw X) (r : Draw (X × X)) (f g : X → ℝ) :=
  r.E (fun z => f z.1*g z.2)-p.E f*q.E g

/-- Expand covariance by style pair, canceling the independent pilot term (sec:moving). -/
lemma split_gap (d : LocalTests X) (f g : X → ℝ) :
    gapAt (side d) (side d) (pairs d) f g =
      u^2*gapAt d.line d.line d.P f g+
      u*(1-u)*gapAt d.line d.batch d.J f g+
      u*(1-u)*gapAt d.batch d.line (d.J.map Prod.swap) f g := by
  simp only [gapAt,side,pairs,LocalTests.I,blend_E,Draw.product_E,Draw.scale,Draw.scale']
  ring
variable (h : Valid d)
include h

/-- The blended law has the specified first marginal (sec:moving). -/
lemma pair_left (f : X → ℝ) : (pairs d).E (fun z => f z.1) = (side d).E f := by
  simp only [side,pairs,LocalTests.I,blend_E,h.lines.left,h.batches.left,h.batches.swap.left,
    Draw.product_E,Draw.const]
  ring

/-- The blended law has the same second marginal (sec:moving). -/
lemma pair_right (f : X → ℝ) : (pairs d).E (fun z => f z.2) = (side d).E f := by
  simp only [side,pairs,LocalTests.I,blend_E,h.lines.right,h.batches.right,h.batches.swap.right,
    Draw.product_E,Draw.const]
  ring

/-- Prove the mixed correlation bound using opposite Young weights on the mixed terms
(sec:moving). -/
theorem Valid.mixed : Coupled (side d) (side d) (pairs d) W.s₁ := by
  refine ⟨pair_left h,pair_right h,?_⟩
  intro f g a ha
  change 2*|gapAt (side d) (side d) (pairs d) f g| ≤ _
  rw [split_gap]
  have hj := h.batches.cov f g (a*W.ratio) (mul_pos ha W.ratio_pos)
  have hk := h.batches.swap.cov f g (a*W.ratio⁻¹) (mul_pos ha (inv_pos.mpr W.ratio_pos))
  rw [mul_inv] at hj
  rw [mul_inv,inv_inv] at hk
  refine le_trans (weighted (mul_nonneg ha.le (variance_pos d.line f))
    (mul_nonneg (inv_nonneg.mpr ha.le) (variance_pos d.line g))
    (c:=a*Moving.variance d.batch f) (d:=a⁻¹*Moving.variance d.batch g)
    (h.lines.cov _ _ _ ha) ?_ ?_) ?_
  · unfold gapAt
    linarith only [hj]
  · unfold gapAt
    linarith only [hk]
  · apply mul_le_mul_of_nonneg_left _ s₁_pos.le
    unfold side
    linarith only [mul_le_mul_of_nonneg_left (blend_variance d.line d.batch f) ha.le,
      mul_le_mul_of_nonneg_left (blend_variance d.line d.batch g) (inv_nonneg.mpr ha.le)]

end Pool
end MIPStar.GapFormal.HalfGap
end
