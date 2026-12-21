import Connes.GapFormal.MessageBits
import Connes.GapFormal.Capped

/-! Dinur/paper/costscaleprice.tex sec:scaleprice. The two endpoint types
share full and prefix widths. Distinguish both types of lines and batches. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice

section
open Signal Connes.Dinur SecantRun
set_option maxHeartbeats 1000000

/-- The actual integer lengths, in the format order of SecantPacking. -/
def widths : WidthLaw Format where
  p := marginal
  ask := ![426,789,633,293,311,329,347,365,383,401,419,437,455,473,491,509,527,545,563,581,
    599,424,787]
  reply := ![270,84,504,1026,1026,1026,1026,1026,1026,1026,1026,1026,1026,1026,1026,1026,
    1026,1026,1026,1026,1026,270,84]

/-- The two centered exponential bounds hold for the lengths actually used. -/
theorem tails : widths.Tail 4048 2060302 1268503 (87/10) := by
  have q : (fun i => (widths.ask i : ℝ)) = questions := by
    funext i
    fin_cases i <;> norm_num [widths,questions]
  have a : (fun i => (widths.reply i : ℝ)) = answers := by
    funext i
    fin_cases i <;> norm_num [widths,answers]
  rw [WidthLaw.Tail,q,a]
  norm_num only [Nat.cast_ofNat]
  exact ⟨questions_cost,answers_cost⟩

/-- Uniform allowance before either supremum. -/
theorem cutoff : (4992542905:ℝ)/9998852543 + 4*Real.exp (-(87/10)) < 499978/1000000 := by
  have e := Real.sum_le_exp_of_nonneg (x:=87/100) (by norm_num) 10
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have b : (238691/100000:ℝ) ≤ Real.exp (87/100) := by linarith only [e]
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 238691/100000) b 10
  rw [← Real.exp_nat_mul,show (↑(10:ℕ):ℝ)*(87/100)=87/10 by norm_num] at g
  have tail : Real.exp (-(87/10)) ≤ 1/(238691/100000:ℝ)^10 := by
    rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    exact g
  linarith only [tail]

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {G : Game X Y A B} {c : Codec widths X A} {e : Codec widths Y B}

/-- Structural checks for a terminal game. A single projection to the list of formats suffices
even when the laws of the two parties are dependent. -/
structure Slot (G : Game X Y A B) (c : Codec widths X A) (e : Codec widths Y B) : Prop where
  nz : G.total ≠ 0
  discrete : Discrete G
  comparison : Comparison G
  mirrors : Mirrors G.V
  visible : Visible G c e
  left : push (fun z : X × Y => G.μ z.1 z.2) (fun z => c.kind z.1) = marginal
  right : push (fun z : X × Y => G.μ z.1 z.2) (fun z => e.kind z.2) = marginal

/-- The table of the actual capped 4,048-fold product. -/
def Slot.packet (s : Slot G c e) (n q a : ℕ) : CGame :=
  encodeGame (capped G c e n q a)
    (Discrete.mapped_game _ _ _ _ (Discrete.power G s.discrete _))

/-- Actual integer table of 4,048 trials at the payload and answer caps of Scale Price. -/
def Slot.game (s : Slot G c e) := s.packet 4048 2060302 1268503

/-- Convert a generic capped power into a finite table with both values and all four bounds. -/
private theorem Slot.generic [Nonempty X] [Nonempty Y] (s : Slot G c e)
    {n q a : ℕ} {v b z : ℝ} (t : widths.Tail n q a b)
    (h : (G.pow n).qValue ≤ v) (hv : v + 4*Real.exp (-b) < z) :
    let C := s.packet n q a
    C.coValue = 1 ∧ C.qValue < z ∧ C.nX ≤ 2^(q+1) ∧ C.nY ≤ 2^(q+1) ∧
      C.nA ≤ 2^a ∧ C.nB ≤ 2^a := by
  have hd : Discrete (capped G c e n q a) :=
    Discrete.mapped_game _ _ _ _ (Discrete.power G s.discrete _)
  have ht : (capped G c e n q a).total ≠ 0 := by
    rw [capped,mapped_total,Game.total_pow]
    exact pow_ne_zero _ s.nz
  obtain ⟨u,w⟩ := encode_values _ hd
  have co := Mirrors.co_one _ (capped_mirrors G c e s.mirrors s.visible _ _ _) ht
  exact ⟨u.trans co,w.trans_lt ((capped_bound G c e s.left s.right t h).trans_lt hv),
    c.question_card n q,e.question_card n q,(Fintype.card_fin _).le,(Fintype.card_fin _).le⟩

/-- End of the argument after bounding the uncapped finite value. -/
theorem Slot.packed [Nonempty X] [Nonempty Y] (s : Slot G c e)
    (h : (G.pow 4048).qValue ≤ 4992542905/9998852543) :
    let C := s.game
    C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 := by
  have t := s.generic tails h cutoff
  rw [show 2060302+1 = (2060303:ℕ) by rfl] at t
  obtain ⟨co,q,hx,hy,ha,hb⟩ := t
  exact ⟨co,q,q.trans (by norm_num),hx,hy,ha,hb,scale_caps s.game hx hy ha hb⟩

end

/-! Dinur/paper/costscaleprice.tex, sec:scaleprice. Retain the game before capping.
Both roles use the same type of question, answer and codec in the constructed trial. -/
open Signal
set_option maxHeartbeats 1000000

/-- The trial, visible codec and exact uncapped estimate in sec:scaleprice.
The slot contains the marginal laws, perfect mirrors and finite integer realization. -/
def HasTrial : Prop :=
  ∃ (X D : Type) (_ : Fintype X) (_ : Fintype D)
    (G : Game X X D D) (c : Codec widths X D),
    Nonempty X ∧ Slot G c c ∧ (G.pow 4048).qValue ≤ 4992542905/9998852543

/-- Pass the sec:scaleprice four-tail bound to the actual finite description, retaining
the rational part and the exponential tail without any final decimal rounding. -/
theorem Slot.precise {X D : Type} [Fintype X] [Fintype D]
    {G : Game X X D D} {c : Codec widths X D} (s : Slot G c c)
    (h : (G.pow 4048).qValue ≤ 4992542905/9998852543) :
    s.game.qValue ≤ 4992542905/9998852543 + 4 * Real.exp (-(87/10)) := by
  have hd : Discrete (capped G c c 4048 2060302 1268503) :=
    Discrete.mapped_game _ _ _ _ (Discrete.power G s.discrete _)
  exact (encode_values _ hd).2.trans_le (capped_bound G c c s.left s.right tails h)

end MIPStar.GapFormal.ScalePrice
