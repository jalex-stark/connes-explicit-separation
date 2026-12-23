import Connes.HalfGap.Base
import Connes.HalfGap.Game.Charge
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Lemmas.Samples

/-! costlinden.tex. The test at a position is oriented by the pair of colors. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {X A : Type} [Fintype X] [Nonempty X] [Fintype A] {G : Game X X A A}

/-- No equality at this site when the two curves have the same role. -/
def skipGame (X A : Type) [Fintype X] [Nonempty X] : Game X X A A :=
  freeGame fun _ _ _ _ => true

/-- Role zero uses the first question, with the order reversed if it is on the right. -/
def orient (G : Game X X A A) (i j : Bit) :=
  if i ≠ j then (if i = 0 then G else other G) else skipGame X A

omit [Fintype A] in
lemma orient_free (g : Free G) (i j : Bit) : Free (orient G i j) := by
  unfold orient
  split
  · split
    · exact g
    · exact uniform _
  · exact uniform _

omit [Fintype A] in
lemma orient_comparison (h : Comparison G) (i j : Bit) : Comparison (orient G i j) := by
  unfold orient
  split
  · split
    · exact h
    · exact other_cmp h
  · exact ⟨Unit,inferInstance,fun _ _ _ => (),fun _ _ _ => (),fun _ _ _ _ => by simp [skipGame,
      freeGame]⟩

omit [Fintype A] in
lemma orient_total (ht : G.total ≠ 0) (i j : Bit) : (orient G i j).total ≠ 0 := by
  unfold orient
  split
  · split
    · exact ht
    · exact (free_total _).trans_ne one_ne_zero
  · exact (free_total _).trans_ne one_ne_zero

/-- Count only the gaps of the comparisons that are actually performed. -/
theorem orient_gap (g : Free G) {δ : ℝ} (hq : G.qValue ≤ 1-δ) (i j : Bit) :
    (orient G i j).qValue ≤ 1-(if i ≠ j then δ else 0) := by
  unfold orient
  split
  · split
    · exact hq
    · exact (other_le g).trans hq
  · rw [sub_zero]
    exact Game.qValue_le_one _

end MIPStar.GapFormal.HalfGap
end

/-! costlinden.tex. Vertex lengths and exact number of selected positions. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset
open scoped Classical
set_option maxHeartbeats 800000
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Area (F : Type) := Site (Fin 3) F

abbrev Quad (F : Type) := Address (Fin 3) F F

abbrev Vertex (F : Type) := Color × Quad F

abbrev Pad := Fin (2^20)

abbrev Layout (F : Type) := Area F ≃ Position Pad

lemma colors : Fintype.card Color = 128 := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  norm_num

omit [Field F] [DecidableEq F] in
lemma area_card (q : Fintype.card F = 128) : Fintype.card (Area F) = 268435456 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,q]
  norm_num

/-- A binary layout of the required size exists without an ordering assumption. -/
def layout (q : Fintype.card F = 128) : Layout F :=
  Fintype.equivOfCardEq (by
    rw [area_card q,Fintype.card_prod,Fintype.card_prod,colors,ZMod.card,Fintype.card_fin]
    norm_num)

omit [Field F] [DecidableEq F] in
lemma selected (q : Fintype.card F = 128) (a : Layout F) {c b : Color} (ne : c ≠ b) :
    (univ.filter fun i => ¬ role a c i ≠ role a b i).card = 134217728 := by
  have z := selection a ne
  rw [area_card q] at z
  omega

omit [Field F] [DecidableEq F] in
/-- Seven color bits and fifteen coefficients of seven bits each. -/
lemma vertex_size (q : Fintype.card F = 128) : Fintype.card (Vertex F) = 2^112 := by
  rw [Fintype.card_prod,colors,address_card,Fintype.card_fin,q]
  norm_num [Nat.choose]

end MIPStar.GapFormal.HalfGap
end

/-! costlinden.tex. One independent measurement for each position, switching roles by color. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal ScalePrice.Wire Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {X A : Type} [Fintype X] [Nonempty X] [Fintype A] [Nonempty A]
  (d : Projection F F X) (a : Layout F)
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (S : Play (Quad F) (Quad F) (Area F) A A ι κ)
  {G : Game X X A A} {c b : Color}

/-- Full seven-bit letter, with no coefficient dropped. -/
def letter (z : F ≃ X) : Projection F F X where
  π := AddMonoidHom.id _
  onto := Function.surjective_id
  name := z
  law := uniform_equiv z

omit [DecidableEq F] in
/-- Before fixing the screen, different sites give independent uniform questions. -/
theorem independent :
    Letters (Draw.uniform (Quad F)) (fun t i => word d i t) := allLetters d

/-- The family of games corresponding to a fixed ordered pair of colors. -/
def views (a : Layout F) (G : Game X X A A) (c b : Color) (i : Area F) :=
  orient G (role a c i) (role a b i)

/-- The complete record comparison uses every selected site. -/
def matchesAll (G : Game X X A A) (v w : Vertex F) (u z : Area F → A) :=
  decide (∀ i, pattern (views a G v.1 w.1) (word d) (word d) v.2 w.2 u z i = true)

/-- The three quantities in the abstention calculation on a fixed ordered edge. -/
theorem words (q : Fintype.card F = 128) (ne : c ≠ b)
    (g : Free G) (cmp : Comparison G) (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1-0.38562/5218.376) :
    let P := planeProb S (inspect (Fin 3) F) (views a G c b) (word d) (word d)
    let U := HalfGap.sample S (views a G c b) (word d) (word d) (fun _ => 1)
    U ≤ 0.002249*((sA S+sB S)/2)+1.015863*(U-P) :=
  planes_bound d S q (sel:=fun i => role a c i ≠ role a b i) (selected q a ne).le
    (fun _ => orient_free g _ _) (fun _ => orient_comparison cmp _ _)
    (fun _ => orient_total ht _ _) (fun _ => orient_gap g hq _ _)

omit [Nonempty A] in
/-- A failure of the random plane check implies a failure of the complete comparison. -/
theorem complete_le :
    prob (Draw.uniform (Quad F)) (Draw.uniform (Quad F)) S.ψ S.alice S.bob
      (fun i j u z => if matchesAll d a G (c,i) (b,j) u z then 1 else 0) ≤
    planeProb S (inspect (Fin 3) F) (views a G c b) (word d) (word d) := by
  have e : (fun i j u z => if matchesAll d a G (c,i) (b,j) u z then (1:ℝ) else 0) =
      (fun i j u z => hit id (pattern (views a G c b) (word d) (word d) i j u z)) := by
    funext i j u z
    simp [matchesAll,hit]
  rw [e]
  unfold planeProb
  rw [avg_sample]
  apply mono
  intro m
  rw [← (inspect (Fin 3) F).μ.const (hit id m)]
  refine Draw.mono _ fun h => ?_
  simp only [hit,id_eq]
  split
  · rename_i h
    rw [if_pos (fun u => h _)]
  · split <;> norm_num

end MIPStar.GapFormal.HalfGap
end

/-! costlinden.tex. Evaluate the role bit locally on each copy of the mirror strategy. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Power Signal Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {X A Z E : Type} [Fintype X] [Nonempty X] [Fintype E]
  {G : Game X X A A} (S : Synchronous Z E)
  (l m : X → Z) (f g : X → E → A)
  (win : ∀ x y u v, S.corr (l x) (m y) u v ≠ 0 → G.V x y (f x u) (g y v) = true)

include win in
/-- The same correlation plays both orders of a selected comparison perfectly. -/
lemma selected_win (x y : X) (u v : E) (i j : Bit)
    (h : S.corr (if i = 0 then l x else m x) (if j = 0 then l y else m y) u v ≠ 0) :
    (orient G i j).V x y ((if i = 0 then f x else g x) u)
      ((if j = 0 then f y else g y) v) = true := by
  have bit (z : Bit) : z = 0 ∨ z = 1 := (by decide : ∀ w : Bit, w = 0 ∨ w = 1) z
  rcases bit i with rfl|rfl <;> rcases bit j with rfl|rfl <;>
    simp [orient,other,skipGame,freeGame] at h ⊢
  · exact win _ _ _ _ h
  · rw [S.symmetric] at h
    exact win _ _ _ _ h
variable {F : Type} [Field F] [Fintype F]
  (d : Projection F F X) (a : Layout F)

end MIPStar.GapFormal.HalfGap
end

/-! sec:colors with 128 colors. Two independently uniform colors, conditioned to differ. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Finset
open ScalePrice (Odds FiniteOdds)
open scoped Classical
set_option maxHeartbeats 1000000
local notation "U" => Draw.uniform

def offWeight (w : Color × Color) := if w.1 = w.2 then (0:ℝ) else 1/16256

lemma off_sum (g : Color × Color → ℝ) :
    (∑ z, offWeight z*g z) =
      ((∑ i, ∑ j, g (i,j)) - ∑ i, g (i,i))/16256 := by
  rw [Fintype.sum_prod_type,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  have d : (∑ j, if i = j then g (i,j) else 0) = g (i,i) := by simp
  conv_rhs => lhs; rhs; rw [← d]
  rw [← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun j _ => by
    unfold offWeight
    dsimp only
    split <;> ring

def offColors : Draw (Color × Color) where
  w := offWeight
  pos z := by unfold offWeight; split <;> norm_num
  total := by
    have e := off_sum (fun _ => 1)
    simp at e
    norm_num at e
    exact e

theorem decomposition (g : Color → Color → ℝ) :
    (U Color).E (fun c => (U Color).E (g c)) =
      1/128*(U Color).E (fun c => g c c) +
      (1-1/128)*offColors.E (fun z => g z.1 z.2) := by
  simp only [Draw.E,offColors,Draw.uniform,colors,off_sum,← Finset.mul_sum]
  norm_num
  ring

lemma off_left (g : Color → ℝ) :
    offColors.E (fun z => g z.1) = (U Color).E g := by
  have e := decomposition (fun c _ => g c)
  simp only [Draw.const] at e
  linarith only [e]

lemma off_swap (f : Color × Color → ℝ) :
    offColors.E (fun z => f z.swap) = offColors.E f := by
  simp only [Draw.E,offColors,off_sum,Prod.swap_prod_mk]
  rw [sum_comm (f:=fun i j => f (j,i))]

lemma off_odds : FiniteOdds offColors := by
  intro z
  unfold offColors offWeight
  dsimp only
  split
  · exact Odds.zero
  · exact ⟨1,16256,by decide,by norm_num⟩

theorem off_mono {f g : Color × Color → ℝ}
    (h : ∀ c b, c ≠ b → f (c,b) ≤ g (c,b)) :
    offColors.E f ≤ offColors.E g := by
  refine sum_le_sum fun z _ => ?_
  by_cases ne : z.1 = z.2
  · simp [offColors,offWeight,ne]
  exact mul_le_mul_of_nonneg_left (h _ _ ne) (offColors.pos _)

end MIPStar.GapFormal.HalfGap
end

/-! sec:colors. Uniform words at both ends of a distinct-color edge. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Finset
open ScalePrice (FiniteOdds)
open ScalePrice.Wire (uniform_prod)
open scoped Classical
set_option maxHeartbeats 900000
local notation "U" => Draw.uniform

abbrev Addr (W : Type) := Color × W
variable (W : Type) [Fintype W] [Nonempty W]

def edges : Draw (Addr W × Addr W) :=
  offColors.bind fun z => ((U W).product (U W)).map fun e => ((z.1,e.1),(z.2,e.2))

lemma edges_odds : FiniteOdds (edges W) :=
  off_odds.bind fun _ => ((FiniteOdds.uniform W).product (FiniteOdds.uniform W)).map _

lemma edges_eq (g : Addr W × Addr W → ℝ) :
    (edges W).E g =
      offColors.E (fun z => (U W).E fun i => (U W).E fun j => g ((z.1,i),(z.2,j))) := by
  simp only [edges,Draw.bind_E,Draw.map_E,Draw.product_E]

lemma edges_left (g : Addr W → ℝ) :
    (edges W).E (fun z => g z.1) = (U (Addr W)).E g := by
  rw [edges_eq,uniform_prod]
  simp only [Draw.const]
  exact off_left (fun c => (U W).E (fun i => g (c,i)))

lemma edges_swap (g : Addr W × Addr W → ℝ) :
    (edges W).E (fun z => g z.swap) = (edges W).E g := by
  rw [edges_eq,edges_eq,← off_swap]
  refine offColors.cong fun z => ?_
  exact (U W).flip (U W) (fun i j => g ((z.1,j),(z.2,i)))

lemma edges_right (g : Addr W → ℝ) :
    (edges W).E (fun z => g z.2) = (U (Addr W)).E g :=
  (edges_swap W (fun z => g z.1)).trans (edges_left W g)

lemma edges_mid (f g : Addr W → ℝ) :
    (edges W).E (fun z => (f z.1+g z.2)/2) =
      ((U (Addr W)).E f+(U (Addr W)).E g)/2 := by
  simp only [div_eq_mul_inv,Draw.scale',Draw.add,edges_left,edges_right]

theorem edges_mono {f g : Addr W × Addr W → ℝ}
    (h : ∀ v w : Addr W, v.1 ≠ w.1 → f (v,w) ≤ g (v,w)) :
    (edges W).E f ≤ (edges W).E g := by
  rw [edges_eq,edges_eq]
  exact off_mono fun _ _ ne => (U W).mono fun _ => (U W).mono fun _ => h _ _ ne

end MIPStar.GapFormal.HalfGap
end

/-! Moment curve in dimension seventeen and the root bound of sixteen. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open ScalePrice.Wire (evalAt evaluate poly coeff_at poly_degree root_set uniform_prod uniform_equiv)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

section

/-- Sixteen transverse line coordinates (sec:directions). -/
abbrev Tail (F : Type) := Fin 16 → F

/-- Linear change of coordinates on the point space (sec:directions). -/
abbrev Chart (F : Type) [Field F] := Point F ≃ₗ[F] Point F

/-- Curve direction with coordinates one through the sixteenth power (sec:directions). -/
def direction (s : F) : Point F := fun i => s^i.val

/-- The first direction coordinate is one (sec:directions). -/
lemma start (s : F) : direction s 0 = 1 := by simp [direction]

/-- Subtract the slope direction to recover the sixteen intercept coordinates (sec:directions). -/
def base (s : F) : Point F →ₗ[F] Tail F where
  toFun x := fun i => x i.succ - x 0 * direction s i.succ
  map_add' x y := by funext i; simp only [Pi.add_apply,add_mul]; ring
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    ring

/-- Name the line through a point at a chosen direction parameter (sec:directions). -/
def name (x : Point F) (s : F) : Line F := Fin.cons s (base s x)

/-- Evaluate the named line using its first coordinate as parameter (sec:directions). -/
def run (w : Line F) (t : F) : Point F := Fin.cons 0 (Fin.tail w) + t • direction (w 0)

/-- The first coordinate of a line point equals the parameter (sec:directions). -/
lemma param (w : Line F) (t : F) : run w t 0 = t := by
  simp [run,start]

/-- Each tail coordinate is the intercept plus its slope contribution (sec:directions). -/
lemma tail (w : Line F) (t : F) (i : Fin 16) :
    run w t i.succ = w i.succ+t*direction (w 0) i.succ := by
  simp [run,Fin.tail]

/-- Renaming a point on the line recovers the same line (sec:directions). -/
lemma point_line (w : Line F) (t : F) : name (run w t) (w 0) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [name]
  · simp [name,base,param,tail]

/-- Evaluating the named line at the original first coordinate recovers the point
(sec:directions). -/
lemma line_point (x : Point F) (s : F) : run (name x s) (x 0) = x := by
  funext i
  refine Fin.cases (param _ _) (fun j => ?_) i
  simp [tail,name,base]

/-- The line name stores the slope in the first coordinate (sec:directions). -/
lemma slope (x : Point F) (s : F) : name x s 0 = s := Fin.cons_zero ..

/-- The intercept map kills the direction vector (sec:directions). -/
lemma direction_mem (s : F) : base s (direction s) = 0 := by
  funext i
  simp [base,start]

/-- Every intercept vector occurs at the fixed slope (sec:directions). -/
lemma base_onto (s : F) : Function.Surjective (base s) := by
  intro u
  exact ⟨Fin.cons 0 u, by ext i; simp [base]⟩

/-- Uniform point and slope are equivalent to uniform line and parameter (sec:directions). -/
def coordinates (c : Chart F) : Point F × F ≃ Line F × F where
  toFun z := (name (c z.1) z.2,c z.1 0)
  invFun z := (c.symm (run z.1 z.2),z.1 0)
  left_inv z := by simp only [line_point,slope,c.symm_apply_apply]
  right_inv z := by simp only [c.apply_symm_apply,point_line,param]
variable [Fintype F]

/-- Uniform choice of a curve direction through a point in chart coordinates (sec:directions). -/
def through (c : Chart F) (x : Point F) : Draw (Line F) :=
  (Draw.uniform F).map (name (c x))

/-- Exchange sampling a point and incident line for a line and uniform line parameter
(sec:directions). -/
theorem through_E (c : Chart F) (g : Point F → Line F → ℝ) :
    (Draw.uniform (Point F)).E (fun x => (through c x).E fun w => g x w) =
    (Draw.uniform (Line F)).E fun w =>
      (Draw.uniform F).E fun t => g (c.symm (run w t)) w := by
  have h := uniform_equiv (coordinates c) (fun z => g (c.symm (run z.1 z.2)) z.1)
  simpa only [uniform_prod,coordinates,Equiv.coe_fn_mk,line_point,c.symm_apply_apply,
    through,Draw.map_E] using h
end

section
variable (f : Dual F (Point F))

/-- Coefficients of a linear frequency on the coordinate basis (sec:directions). -/
def weights : Point F := fun i => f (Pi.single i 1)

/-- Expand a linear frequency in the coordinate basis (sec:directions). -/
lemma form_at (x : Point F) : f x = ∑ i, weights f i*x i := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum,map_smul,smul_eq_mul,weights,mul_comm]

/-- A frequency on the curve is a degree-at-most-sixteen evaluation (sec:directions). -/
lemma eval_dir (s : F) : f (direction s) = evalAt (n:=16) s (weights f) := by
  rw [evaluate,form_at]
  rfl

/-- A nonzero frequency gives a nonzero coefficient polynomial (sec:directions). -/
lemma nonzero (h : f ≠ 0) : poly (n:=16) (weights f) ≠ 0 := by
  intro he
  have z (i : Fin 17) : weights f i = 0 := by
    rw [← coeff_at (n:=16) (weights f) i,he,Polynomial.coeff_zero]
  apply h
  apply LinearMap.ext
  intro x
  simp [form_at f x,z]
variable [Fintype F]

/-- At most sixteen directions annihilate a nonzero frequency (sec:directions). -/
lemma roots (h : f ≠ 0) : #{s : F | f (direction s) = 0} ≤ 16 := by
  simp only [eval_dir,evalAt]
  exact root_set (nonzero f h) (poly_degree _)

/-- Enumerate the dual space of a finite vector space (sec:directions). -/
scoped instance dualSpace (K V : Type) [Field K] [AddCommGroup V]
    [Module K V] [Fintype V] : Fintype (Dual K V) := dualEnum K V
variable [CharP F 2]

/-- Walsh probe corresponding to the intercept map at one slope (sec:directions). -/
def probe (s : F) : Probe (walsh F (Tail F)) (walsh F (Point F)) :=
  linearProbe (base s) (base_onto s)

/-- A frequency visible through the intercept probe must kill the direction (sec:directions). -/
lemma hit {s : F} (h : (probe s).hits f) : f (direction s) = 0 := by
  obtain ⟨g,rfl⟩ := h
  change g (base s (direction s)) = 0
  rw [direction_mem,map_zero]

omit [CharP F 2] [Fintype F] in
/-- Convert a support count into a uniform indicator bound (sec:directions). -/
lemma fraction {Ω : Type} [Fintype Ω] (p : Ω → Prop) {k : ℕ}
    (h : #{o | p o} ≤ k) : mean (fun o => bit (p o)) ≤ (k:ℝ)/Fintype.card Ω := by
  simp only [mean,bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

/-- Bound the incidence fraction for any injectively indexed set of slopes (sec:directions). -/
theorem incidence {Ω : Type} [Fintype Ω] {v : Ω → F} (h : Function.Injective v) :
    Probe.Incidence (fun o => probe (v o)) (16/Fintype.card Ω) := by
  intro j hj
  have sub : (univ.filter fun o => (probe (v o)).hits j).image v ⊆
      univ.filter (fun s => j (direction s) = 0) := by
    intro s hs
    obtain ⟨o,ho,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_univ _,hit _ (mem_filter.mp ho).2⟩
  have e := (card_le_card sub).trans (roots j hj)
  rw [card_image_of_injective _ h] at e
  simpa only [Nat.cast_ofNat] using fraction (fun o => (probe (v o)).hits j) e
end
end MIPStar.GapFormal.HalfGap.Curve
end

/-! Chart and degree-thirteen restrictions on the line alphabet. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt root_set)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

def Individual (n : ℕ) (f : Point F → F) : Prop :=
  ∀ j : Fin 17, ∀ z : Point F, Degree n (fun t => f (Function.update z j t))

abbrev Grid := Fin 17 → Fin 14

def grid (E : Fin 14 ↪ F) (u : Grid) : Point F := fun i => E (u i)

section
variable (s : Fin 17 ↪ F)

/-- Send a coordinate vector to its linear combination of the seventeen chosen directions
(sec:directions). -/
def synthesis : Point F →ₗ[F] Point F where
  toFun z := ∑ i, z i • direction (s i)
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' x y := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

/-- The images of the coordinate basis vectors are the selected curve directions
(sec:directions). -/
lemma column (i : Fin 17) :
    synthesis s (Pi.single i 1) = direction (s i) := by
  simp [synthesis,Pi.single_apply,ite_smul]
variable [Fintype F]

/-- Seventeen distinct direction parameters give an invertible synthesis map (sec:directions). -/
theorem bijective : Function.Bijective (synthesis s) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨LinearMap.dualMap_injective_iff.mp ?_,rfl⟩
  intro f g h
  by_contra ne
  have z : univ.image s ⊆ univ.filter (fun t => (f-g) (direction t) = 0) := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    apply mem_filter.mpr
    rw [LinearMap.sub_apply,sub_eq_zero,← column]
    exact ⟨mem_univ _,LinearMap.congr_fun h (Pi.single i 1)⟩
  have m := (card_le_card z).trans (Curve.roots _ (sub_ne_zero.mpr ne))
  rw [card_image_of_injective _ s.injective,card_univ,Fintype.card_fin] at m
  omega

/-- Linear coordinate chart determined by the selected directions (sec:directions). -/
def chart : Chart F := LinearEquiv.ofBijective (synthesis s) (bijective s)

/-- Varying one chart coordinate traces the associated line (sec:directions). -/
lemma patch (z : Point F) (j : Fin 17) (t : F) :
    chart s (Function.update z j t) =
      chart s (Function.update z j 0) + t • direction (s j) := by
  have e : Function.update z j t = Function.update z j 0 + t • (Pi.single j 1 : Point F) := by
    funext i
    by_cases h : i = j
    · subst i; simp
    · simp [h,Function.update_of_ne]
  rw [e,map_add,map_smul,show chart s (Pi.single j 1) = _ from column s j]

/-- A legal function has degree at most thirteen on every line in a curve direction
(sec:directions). -/
def Legal (f : Point F → F) : Prop :=
  ∀ (x : Point F) (d : F), Degree 13 (fun t => f (x+t • direction d))

/-- Legal functions have individual degree at most thirteen in the chart (sec:directions). -/
theorem coordinates {f : Point F → F} (h : Legal f) :
    Individual 13 (fun z => f (chart s z)) := by
  intro j z
  have b := h (chart s (Function.update z j 0)) (s j)
  convert b using 1
  funext t
  exact congrArg f (patch s z j t)
end

section

/-- Alphabet of functions satisfying every directional degree restriction (sec:directions). -/
abbrev Label (F : Type) [Field F] := {f : Point F → F // Legal f}

/-- A legal function or the distinguished failure outcome (sec:directions). -/
abbrev Outcome (F : Type) [Field F] := Option (Label F)

/-- The identically zero function is a legal label (sec:directions). -/
def zero : Label F := ⟨fun _ => 0,fun _ _ => Degree.const 13 0⟩

/-- Decode a failure to the zero function when a total readout is needed (sec:directions). -/
def decoded (l : Outcome F) : Label F := l.getD zero

/-- Success means the outcome contains a legal function (sec:directions). -/
def ok (l : Outcome F) := l.isSome

/-- A legal label restricts to a degree-thirteen polynomial on a named line (sec:directions). -/
lemma line_degree (l : Label F) (w : Line F) :
    Degree 13 (fun t => l.val (run w t)) := l.property (Fin.cons 0 (Fin.tail w)) (w 0)

/-- Choose fourteen coefficients for the predicted line answer (sec:directions). -/
def answer (l : Outcome F) (w : Line F) : Word F :=
  (line_degree (decoded l) w).letters.choose

/-- The chosen coefficients evaluate to the decoded label along the entire line (sec:directions). -/
lemma predicts (l : Outcome F) (w : Line F) (t : F) :
    evalAt (n:=13) t (answer l w) = (decoded l).val (run w t) :=
  (line_degree (decoded l) w).letters.choose_spec t
variable [Fintype F] (s : Fin 17 ↪ F)

/-- Read the decoded label in chart coordinates (sec:directions). -/
def reading (l : Outcome F) (z : Point F) := (decoded l).val (chart s z)

/-- Evaluate a line word at the first chart coordinate of the point (sec:directions). -/
def scalar (z : Point F) (v : Word F) := evalAt (n:=13) (chart s z 0) v

/-- An incident predicted line returns exactly the chart-coordinate reading (sec:directions). -/
theorem accurate (l : Outcome F) (z : Point F) (w : Line F)
    (h : (through (chart s) z).w w ≠ 0) :
    scalar s z (answer l w) = reading s l z := by
  obtain ⟨t,_,rfl⟩ := ScalePrice.Wire.preimage h
  rw [scalar,predicts,line_point]
  rfl

/-- Every decoded reading has individual degree at most thirteen (sec:directions). -/
theorem bound (l : Outcome F) : Individual 13 (reading s l) :=
  coordinates s (decoded l).property

end
end MIPStar.GapFormal.HalfGap.Codes
end
