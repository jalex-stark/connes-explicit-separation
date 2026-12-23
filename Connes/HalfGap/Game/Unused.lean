import Connes.HalfGap.Base
import Connes.HalfGap.Game.CastSides
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.IndexedLaw
import Connes.HalfGap.Game.LinePayment
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Surcharge
import Connes.HalfGap.Game.TestImage
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.WideCoarse

/-! Unused format pairs control changes of both signs at the pass midpoint. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
open Form

def quiet : Form → Form → ℝ
  | idle, i => b*amt i
  | i, idle => amt i*b
  | line, full | full, line => πA/2
  | line, pref | pref, line => πA
  | pref, pref => πB
  | _, _ => 0

lemma symm (i j : Form) : quiet i j = quiet j i := by
  cases i <;> cases j <;> simp [quiet,mul_comm]

lemma quiet_nn (i j : Form) : 0 ≤ quiet i j := by
  cases i <;> cases j <;> norm_num [quiet,amt,l,πA,πB,πR,f,a,b,s]

lemma row (i : Form) : ∑ j, wt i j = amt i := by
  cases i <;> norm_num [forms,wt,amt,l,πP,πA,πC,πB,πR,f,a,b,s]

lemma col (j : Form) : ∑ i, wt i j = amt j := by
  cases j <;> norm_num [forms,wt,amt,l,πP,πA,πC,πB,πR,f,a,b,s]

lemma positive_amt (i : Form) : 0 ≤ amt i := by
  cases i <;> norm_num [amt,l,f,a,b,s]

lemma normalized : ∑ i, amt i = 1 := by norm_num [forms,amt,l,f,a,b,s]

/-- Center at the midpoint of the two pass means, so the pass edges alone
pay for the symmetric variation including its shift from the global mean. -/
theorem real_means (u v : Form → ℝ) :
    let m := (u idle+v idle)/2
    b*(∑ i, amt i*((u i-m)^2+(v i-m)^2)) ≤
      ∑ i, ∑ j, quiet i j * (u i - v j)^2 := by
  let h (i : Form) := (u i+v i)/2
  let g (i : Form) := (u i-v i)/2
  have t := Connes.Dinur.Cairn.opposite (g line) (g full) (g pref) (g idle)
  simp only [forms,quiet,amt,l,πA,πB,πR,f,s,a,b]
  unfold g at t
  have t₁ := sq_nonneg (h line-h full)
  have t₂ := sq_nonneg (h line-h pref)
  unfold h at t₁ t₂
  linarith only [t,t₁,t₂]

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Lift the four-mass sign estimate by the real and imaginary coordinates. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
open Connes.Dinur Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Form
local notation "N₂" => BridgeJoin.sq
variable {ι X Y : Type} [Fintype ι] [Fintype X] [Fintype Y]

def mid (u v : Form → ι → ℂ) := (1/2:ℝ) • (u idle + v idle)

lemma scalar (u v : Form → ℂ) :
    let m := (1/2:ℝ) • (u idle+v idle)
    let len := fun z : ℂ => z.re^2+z.im^2
    b*(∑ i, amt i*(len (u i-m)+len (v i-m))) ≤
      ∑ i, ∑ j, quiet i j * len (u i - v j) := by
  dsimp only
  have h := real_means (fun i => (u i).re) (fun i => (v i).re)
  have t := real_means (fun i => (u i).im) (fun i => (v i).im)
  simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,zero_mul,
    add_zero,sub_zero,one_div,inv_mul_eq_div,mul_add,sum_add_distrib]
  simp only [mul_add,sum_add_distrib,add_div] at h t
  linarith only [h,t]

theorem sign_cost (u v : Form → ι → ℂ) :
    b*(∑ i, amt i*(N₂ (u i-mid u v)+N₂ (v i-mid u v))) ≤
      ∑ i, ∑ j, quiet i j * N₂ (u i-v j) := by
  simp only [sq_coords,mid,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,← sum_add_distrib,
    Finset.mul_sum]
  rw [sum_comm]
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun a _ => by
    simpa only [Finset.mul_sum] using scalar (fun i => u i a) (fun i => v i a)

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Marginal laws on the edges suffice except at the independent pass edges. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
open Connes.Dinur Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Form
local notation "N₂" => BridgeJoin.sq
variable {ι X Y : Type} [Fintype ι] [Fintype X] [Fintype Y]
open Image

structure Menu (X Y : Type) [Fintype X] [Fintype Y] where
  L : Form → Draw X
  R : Form → Draw Y
  edge : Form → Form → Draw (X × Y)
  left : ∀ i j f, (edge i j).E (fun z => f z.1) = (L i).E f
  right : ∀ i j f, (edge i j).E (fun z => f z.2) = (R j).E f
  free : ∀ i j, i = idle ∨ j = idle → edge i j = (L i).product (R j)

namespace Menu
variable (m : Menu X Y) (u : X → ι → ℂ) (v : Y → ι → ℂ)

def aL (i : Form) := (m.L i).mean u

def aR (i : Form) := (m.R i).mean v

def center := mid (m.aL u) (m.aR v)

def partL (i : Form) := (m.L i).spread u (m.aL u i)

def partR (i : Form) := (m.R i).spread v (m.aR v i)

def mismatch (i j : Form) := (m.edge i j).E fun z => N₂ (u z.1-v z.2)

lemma cross (i j : Form) (w : ι → ℂ) :
    BridgeWalsh.ip w (m.aL u i-m.aR v j) =
      (m.edge i j).E (fun z => BridgeWalsh.ip w (u z.1-v z.2)) := by
  simp only [ip_sub_r,Draw.sub,aL,aR,Draw.mean_ip]
  rw [m.left i j (fun x => BridgeWalsh.ip w (u x)),m.right i j (fun y => BridgeWalsh.ip w (v y))]

lemma at_le (i j : Form) :
    N₂ (m.aL u i-m.aR v j) ≤ m.mismatch u v i j := by
  let w := m.aL u i-m.aR v j
  have h := (m.edge i j).spread_nn (fun z => u z.1-v z.2) w
  simp only [Draw.spread,sq_sub _ w,Draw.sub,Draw.add,Draw.const,Draw.scale] at h
  have t : (m.edge i j).E (fun z => BridgeWalsh.ip (u z.1-v z.2) w) = N₂ w := by
    simp_rw [ip_sym _ w]
    exact (m.cross u v i j w).symm.trans (ip_self w)
  rw [t] at h
  unfold mismatch
  change N₂ w ≤ _
  linarith only [h]

lemma independent (i j : Form) (h : i = idle ∨ j = idle) :
    m.mismatch u v i j =
      N₂ (m.aL u i-m.aR v j)+m.partL u i+m.partR v j := by
  simp only [mismatch,m.free i j h,Draw.product_E,sq_sub,Draw.sub,Draw.add,Draw.const,
    Draw.scale,partL,partR,aL,aR,Draw.spread_eq,ip_self,← Draw.mean_ip,← Draw.ip_mean]
  ring

end Menu
end MIPStar.GapFormal.HalfGap.Paired
end

/-! Independence pays for the conditional variance within each format. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
open Connes.Dinur Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Form
local notation "N₂" => BridgeJoin.sq
variable {ι X Y : Type} [Fintype ι] [Fintype X] [Fintype Y]
open Image

lemma offset (p : Draw X) (u : X → ι → ℂ) (z : ι → ℂ) :
    p.spread u z = N₂ (p.mean u-z)+p.spread u (p.mean u) := by
  rw [Draw.spread_eq,sq_sub,Draw.spread_eq,ip_self]
  ring

namespace Menu
variable (m : Menu X Y) (u : X → ι → ℂ) (v : Y → ι → ℂ)

def motion (i : Form) := (m.L i).variation (m.R i) u v (m.center u v)

def W := ∑ i, amt i*m.motion u v i

def total (D : X → Y → ℝ) := ∑ i, ∑ j, quiet i j*(m.edge i j).E (fun z => D z.1 z.2)

lemma motion_nn (i : Form) : 0 ≤ m.motion u v i := Draw.variation_nn ..

lemma W_nn : 0 ≤ m.W u v :=
  sum_nonneg (fun i _ => mul_nonneg (positive_amt i) (m.motion_nn u v i))

def drift (i j : Form) :=
  (if j = idle then b*amt i*m.partL u i else 0) +
  (if i = idle then b*amt j*m.partR v j else 0)

lemma collect : (∑ i, ∑ j, m.drift u v i j) =
    b*(∑ i, amt i*(m.partL u i+m.partR v i)) := by
  simp only [drift,sum_add_distrib]
  simp [mul_add,Finset.mul_sum,sum_add_distrib,mul_assoc]

lemma per (i j : Form) :
    quiet i j*N₂ (m.aL u i-m.aR v j)+m.drift u v i j ≤ quiet i j*m.mismatch u v i j := by
  by_cases e : i = idle ∨ j = idle
  · rw [m.independent u v i j e]
    have l : 0 ≤ quiet i j*m.partL u i := mul_nonneg (quiet_nn _ _) (Draw.spread_nn ..)
    have r : 0 ≤ quiet i j*m.partR v j := mul_nonneg (quiet_nn _ _) (Draw.spread_nn ..)
    rw [mul_add,mul_add,add_assoc]
    refine add_le_add le_rfl (add_le_add ?_ ?_)
    · split
      · subst j
        rw [symm i idle]; exact le_rfl
      · exact l
    · split
      · subst i; exact le_rfl
      · exact r
  · rw [not_or] at e
    simp only [drift,if_neg e.1,if_neg e.2,add_zero]
    exact mul_le_mul_of_nonneg_left (m.at_le u v i j) (quiet_nn _ _)

end Menu
end MIPStar.GapFormal.HalfGap.Paired
end

/-! The entire unused derivative price controls variation about one fixed midpoint. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
open Connes.Dinur Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Form
local notation "N₂" => BridgeJoin.sq
variable {ι X Y : Type} [Fintype ι] [Fintype X] [Fintype Y]
open Image
namespace Menu
variable (m : Menu X Y) (u : X → ι → ℂ) (v : Y → ι → ℂ)

lemma pay :
    2*b*m.W u v ≤ ∑ i, ∑ j, quiet i j * m.mismatch u v i j := by
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => m.per u v i j
  simp only [sum_add_distrib] at h
  rw [collect] at h
  refine le_trans ?_ h
  have k := sign_cost (m.aL u) (m.aR v)
  refine le_trans ?_ (add_le_add k le_rfl)
  rw [← mul_add,← sum_add_distrib,W,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [motion,Draw.variation,offset,offset (m.R i)]
  unfold partL partR center aL aR
  ring

theorem control (D : X → Y → ℝ)
    (h : ∀ x y, N₂ (u x-v y) ≤ 1256/1000*D x y) :
    b*m.W u v ≤ 0.628*m.total D := by
  have k : (∑ i, ∑ j, quiet i j*m.mismatch u v i j) ≤ 1256/1000*m.total D := by
    simp only [total,Finset.mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [mul_left_comm (1256/1000:ℝ),← Draw.scale]
    exact mul_le_mul_of_nonneg_left (Draw.mono _ fun z => h z.1 z.2) (quiet_nn _ _)
  linarith only [m.pay u v,k]

lemma variation :
    l*m.motion u v line+f*m.motion u v full ≤ m.W u v := by
  rw [W,forms]
  exact (le_add_of_nonneg_right (mul_nonneg (positive_amt _) (m.motion_nn u v _))).trans
    (le_add_of_nonneg_right (mul_nonneg (positive_amt _) (m.motion_nn u v _)))

end Menu
end MIPStar.GapFormal.HalfGap.Paired
end

/-! Marginal access uses a single fair flag. A pass sees no fresh variables. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)

def flags : Form → Form → Draw Mark
  | line, full => coin.map (fun t => (t,t))
  | full, line => coin.map (fun t => (t,!t))
  | _, _ => coin.product coin

def used (i : Form) (p : Mark) := if i = line then p.1 else p.2

def go (k : Bool) (z : Context F) (i : Form) (h : Mark) (t : Bool) (v : Scene F) :=
  answerAt d k z (i,h) t t v.1 (atBit v.2 k)

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
lemma part (k : Bool) (z : Context F) (i : Form) (h p : Mark) (v : Scene F) :
    answerAt d k z (i,h) p.1 p.2 v.1 (atBit v.2 k) = go d k z i h (used i p) v := by
  cases i <;> rfl

def pass (k : Bool) (z : Context F) (h : Mark) : Prompt F :=
  (front d z.1 (atBit z.1.1 k) (idle,h),(atBit z.2 k,(0,0)),(0 : Geo F))

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
lemma passed (k : Bool) (z : Context F) (h : Mark) (t : Bool) (v : Scene F) :
    go d k z idle h t v = pass d k z h := by
  simp [go,answerAt,localData,substitute,prompt,chosen,stageM,signs,ScalePrice.Feed.mask,
    ScalePrice.Feed.onLine,pass]

lemma fair_flag (i j k : Form) (g : Bool → ℝ) :
    (flags i j).E (fun p => g (used k p)) = coin.E g := by
  cases i <;> cases j <;> cases k <;>
    simp [flags,used,Draw.product_E,Draw.map_E,Draw.const,toss,add_comm]

lemma both_free (i j : Form) (h : i = idle ∨ j = idle) (g : Mark → Mark → ℝ) :
    (key i j).E (fun p => g p.1 p.2) = (U Mark).E fun x => (U Mark).E (g x) := by
  have u : byIndex i j = coin := by
    rcases h with rfl|rfl
    · rfl
    · cases i <;> rfl
  have v : byRole i j = coin := by
    rcases h with rfl|rfl
    · rfl
    · cases i <;> rfl
  simp only [key,u,v,Draw.map_E,Draw.product_E,indep,uniform_prod]
  exact Draw.cong _ fun a => Draw.flip _ _ _

end MIPStar.GapFormal.HalfGap.Paired
end

/-! The actual quiet pairs form a menu on the physical prompts. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)
variable (z : Context F)

def marginalAt (k : Bool) (i : Form) : Draw (Prompt F) :=
  ((U Mark).product (coin.product (U (Scene F)))).map
    fun p => go d k z i p.1 p.2.1 p.2.2

def edgesAt (i j : Form) (q : Draw Mark) : Draw (Prompt F × Prompt F) :=
  ((key i j).product (q.product (U (Scene F)))).map fun p =>
    (go d false z i p.1.1 (used i p.2.1) p.2.2,go d true z j p.1.2 (used j p.2.1) p.2.2)

def FairFlags (q : Draw Mark) := ∀ k g, q.E (fun p => g (used k p)) = coin.E g

lemma ordinary : FairFlags (coin.product coin) := by
  intro k g
  simpa only [flags] using fair_flag line line k g

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma marginals (i j : Form) (q : Draw Mark) (h : FairFlags q) (g : Prompt F → ℝ) :
    (edgesAt d z i j q).E (fun p => g p.1) = (marginalAt d z false i).E g ∧
    (edgesAt d z i j q).E (fun p => g p.2) = (marginalAt d z true j).E g := by
  simp only [edgesAt,marginalAt,Draw.map_E,Draw.product_E]
  constructor
  · refine (first i j (fun x => q.E fun p => (U (Scene F)).E fun v =>
      g (go d false z i x (used i p) v))).trans ?_
    exact Draw.cong _ fun x => h i (fun t => (U (Scene F)).E fun v => g (go d false z i x t v))
  · refine (second i j (fun x => q.E fun p => (U (Scene F)).E fun v =>
      g (go d true z j x (used j p) v))).trans ?_
    exact Draw.cong _ fun x => h j (fun t => (U (Scene F)).E fun v => g (go d true z j x t v))

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma free_edge (i j : Form) (h : i = idle ∨ j = idle) :
    edgesAt d z i j (flags i j) =
      (marginalAt d z false i).product (marginalAt d z true j) := by
  apply Draw.ext
  intro g
  rw [edgesAt,Draw.map_E,Draw.product_E,Draw.product_E]
  rw [both_free i j h (fun x y => ((flags i j).product (U (Scene F))).E fun p =>
    g (go d false z i x (used i p.1) p.2,go d true z j y (used j p.1) p.2))]
  simp only [marginalAt,Draw.map_E,Draw.product_E]
  rcases h with rfl|rfl
  · simp only [passed,Draw.const]
    exact Draw.cong _ fun x => Draw.cong _ fun y => fair_flag idle j j
      (fun t => (U (Scene F)).E fun v => g (pass d false z x,go d true z j y t v))
  · simp only [passed,Draw.const]
    refine Draw.cong _ fun x => ?_
    simp only [Draw.flip (U (Scene F)) (U Mark)]
    rw [Draw.flip coin (U Mark)]
    exact Draw.cong _ fun y => fair_flag i idle i
      (fun t => (U (Scene F)).E fun v => g (go d false z i x t v,pass d true z y))

def localMenu : Menu (Prompt F) (Prompt F) where
  L := marginalAt d z false
  R := marginalAt d z true
  edge i j := edgesAt d z i j (flags i j)
  left i j g := (marginals d z i j _ (fair_flag i j) g).1
  right i j g := (marginals d z i j _ (fair_flag i j) g).2
  free := free_edge d z

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Charge the original second moment at the pass midpoint. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
open Connes.Dinur Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Form
local notation "N₂" => BridgeJoin.sq
variable {ι X Y : Type} [Fintype ι] [Fintype X] [Fintype Y]
open Image
namespace Menu
variable (m : Menu X Y) (u : X → ι → ℂ) (v : Y → ι → ℂ)

def rawMoment := ∑ i, amt i * (((m.L i).E (fun x => N₂ (u x)) +
  (m.R i).E (fun y => N₂ (v y)))/2)

lemma one_moment (p : Draw X) (z : ι → ℂ) :
    p.E (fun x => N₂ (u x)) ≤ 1.008*N₂ z + 126*p.spread u z := by
  rw [Draw.spread,← Draw.scale,← Draw.const p (1.008*N₂ z),← Draw.add]
  refine Draw.mono _ fun x => ?_
  have h := sq_nonnegative (u x - (1.008 : ℝ) • z)
  rw [sq_sub,sq_scale,ip_smul_r] at h
  rw [sq_sub]
  linarith only [h]

theorem moment_bound :
    m.rawMoment u v ≤ 1.008*N₂ (m.center u v) + 126*m.W u v := by
  let z := m.center u v
  have k : ∑ i, amt i * (1.008*N₂ z) = 1.008*N₂ z := by
    rw [← sum_mul,normalized,one_mul]
  change _ ≤ 1.008*N₂ z + _
  rw [← k,W,Finset.mul_sum,← sum_add_distrib,rawMoment]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (126 : ℝ),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (positive_amt i)
  rw [motion,Draw.variation]
  change _ ≤ 1.008*N₂ z + 126*(((m.L i).spread u z+(m.R i).spread v z)/2)
  linarith only [one_moment u (m.L i) z,one_moment v (m.R i) z]

end Menu
end MIPStar.GapFormal.HalfGap.Paired
end

/-! The weighted second moment before conditioning is the menu moment. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)
variable (z : Context F)

def portion (g : Observable F) (i j : Form) (q : Draw Mark) :=
  (key i j).E fun h => q.E fun p =>
    (U (Scene F)).E (see r e c d g z (i,h.1) (j,h.2) p.1 p.2)

def evaluate (g : Observable F) (i j : Form) := portion r e c d z g i j (coin.product coin)

lemma by_form (g : Observable F) :
    given r e c d g z = ∑ i, ∑ j, wt i j * evaluate r e c d z g i j := by
  simp only [given,table,evaluate,portion,Draw.product_E]

lemma seen (i j : Form) (q : Draw Mark) (g : Prompt F → Prompt F → ℝ) :
    portion r e c d z (fun x y _ => g x y) i j q =
      (edgesAt d z i j q).E (fun p => g p.1 p.2) := by
  simp only [portion,edgesAt,Draw.map_E,Draw.product_E]
  refine Draw.cong _ fun h => Draw.cong _ fun p => Draw.cong _ fun v => ?_
  exact congrArg₂ g (part d false z i h.1 p v) (part d true z j h.2 p v)
open Connes.Dinur.BridgeJoin

lemma split_mean (g h : Prompt F → ℝ) :
    given r e c d (fun x y _ => (g x+h y)/2) z =
      ∑ i, amt i * (((marginalAt d z false i).E g +
        (marginalAt d z true i).E h)/2) := by
  have t (i j : Form) : evaluate r e c d z (fun x y _ => (g x+h y)/2) i j =
      ((marginalAt d z false i).E g + (marginalAt d z true j).E h)/2 := by
    rw [evaluate,seen r e c d z i j _ (fun x y => (g x+h y)/2)]
    simp only [div_eq_mul_inv,Draw.scale',Draw.add,
      (marginals d z i j _ ordinary g).1,(marginals d z i j _ ordinary h).2]
  rw [by_form]
  simp only [t,← mul_div_assoc,mul_add,sum_add_distrib,← sum_div,← sum_mul,row]
  congr 2
  rw [sum_comm]
  simp only [← sum_mul,col]

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Separate the six active terms and the derivative cost on all quiet pairs. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)

def lock := coin.map (fun t => (t,t))

def skew := coin.map (fun t => (t,!t))

lemma halves (g : Mark → ℝ) :
    (coin.product coin).E g = (lock.E g + skew.E g)/2 := by
  simp only [lock,skew,Draw.map_E,Draw.product_E,toss,Bool.not_true,Bool.not_false]
  ring
variable (z : Context F) (g : Observable F)

def activePart : Form → Form → ℝ
  | line, line => πP*evaluate r e c d z g line line
  | line, full => πA/2*portion r e c d z g line full skew
  | full, line => πA/2*portion r e c d z g full line lock
  | full, full => πB*evaluate r e c d z g full full
  | full, pref => πC/2*evaluate r e c d z g full pref
  | pref, full => πC/2*evaluate r e c d z g pref full
  | _, _ => 0

lemma halves_part (i j : Form) :
    evaluate r e c d z g i j =
      (portion r e c d z g i j lock + portion r e c d z g i j skew)/2 := by
  simp only [evaluate,portion,halves,div_eq_mul_inv,Draw.scale',Draw.add]

lemma pay_table (i j : Form) :
    wt i j * evaluate r e c d z g i j =
      quiet i j * portion r e c d z g i j (flags i j) + activePart r e c d z g i j := by
  cases i <;> cases j <;>
    simp only [wt,activePart,quiet,flags,zero_mul,zero_add,add_zero] <;> try rfl
  · rw [halves_part,lock]; ring
  · rw [halves_part,skew]; ring

def activeCost := ∑ i, ∑ j, activePart r e c d z g i j

lemma inactive (D : Prompt F → Prompt F → ℝ) (h : ∀ x y t, D x y ≤ g x y t) :
    (localMenu d z).total D + activeCost r e c d z g ≤ given r e c d g z := by
  simp only [by_form,pay_table,sum_add_distrib,activeCost,Menu.total]
  refine add_le_add ?_ le_rfl
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (quiet_nn i j)
  change (edgesAt d z i j (flags i j)).E (fun p => D p.1 p.2) ≤ _
  rw [← seen r e c d z i j (flags i j) D]
  exact Draw.mono _ fun _ => Draw.mono _ fun _ => Draw.mono _ fun _ => h _ _ _

end MIPStar.GapFormal.HalfGap.Paired
end
