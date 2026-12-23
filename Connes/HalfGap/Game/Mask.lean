import Connes.HalfGap.Base
import Connes.HalfGap.Game.Binary
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

section
/-! sec:jet. Split a rounded convolution at one 128-bit digit. -/

namespace MIPStar.GapFormal.HalfGap.Binary

lemma Kpos : 0 < K := by decide

lemma Spos : 0 < S := by decide

lemma km (l : ℕ) : (1 : ℕ) <<< (128*l) = K^l := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

private theorem geom (l : ℕ) : K^l = 1 + (K-1)*((K^l-1)/(K-1)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨a, ha⟩ : ∃ a, K^l = 1 + (K-1)*a := ⟨_,ih⟩
    have e : K^(l+1) = 1 + (K-1)*(1+K*a) := by
      rw [pow_succ,ha,mul_add (K-1),mul_one,← add_assoc,
        show 1+(K-1) = K by decide]
      ring
    rw [e, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < K-1)]

private theorem mask_next (l : ℕ) : mask (l+1) = 2*S-1 + K*mask l := by
  unfold mask
  rw [km, km]
  set a := (K^l-1)/(K-1)
  have e : K^(l+1) = 1 + (K-1)*(1+K*a) := by
    rw [pow_succ,geom l,mul_add (K-1) 1,mul_one,← add_assoc,
      show 1+(K-1) = K by decide]
    unfold a
    ring
  rw [e, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < K-1)]
  ring

lemma round_split (x o l : ℕ) : round x o l = round (x/K^o) 0 l := by
  unfold round
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow, pow_add, pow_mul,
    ← Nat.div_div_eq_div_mul]
  rfl

theorem round_digit {d y : ℕ} (l : ℕ) (hd : d ≤ S*S) :
    round (d+K*y) 0 (l+1) = d/S + K*round y 0 l := by
  have dk : d < K := lt_of_le_of_lt hd (by decide)
  have ds : d/S < 2^61 := by
    exact lt_of_le_of_lt (Nat.div_le_div_right hd) (by decide)
  have h : 2*S-1 < K := by decide
  have top : (d+K*y)/S/K = y/S := by
    rw [Nat.div_div_eq_div_mul, mul_comm S, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ Kpos,Nat.div_eq_of_lt dk,zero_add]
  have bot : ((d+K*y)/S%K) &&& (2*S-1) = d/S := by
    rw [show 2*S-1 = 2^61-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide : 2^61 ∣ K),
      show K*y = S*(2^68*y) from by rw [← mul_assoc]; rfl,
      Nat.add_mul_div_left _ _ Spos]
    have e : 2^68*y = 2^61*(2^7*y) := by rw [← mul_assoc]; rfl
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ds]
  unfold round
  simp only [Nat.shiftRight_eq_div_pow, mul_zero, zero_add, show (2:ℕ)^60 = S by rfl,
    mask_next]
  rw [← Nat.mod_add_div (((d+K*y)/S) &&& (2*S-1 + K*mask l)) K]
  rw [show K = 2^128 from rfl,Nat.and_mod_two_pow,Nat.and_div_two_pow,
    show (2:ℕ)^128 = K from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    bot,top,Nat.add_mul_div_left _ _ Kpos,Nat.div_eq_of_lt h, zero_add]

end MIPStar.GapFormal.HalfGap.Binary
end

/-! sec:jet. A finite sum represented by its value at K and its total.
All claims refer to the coefficients before carrying. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Binary

abbrev Weights := (ℕ → ℝ) → ℝ

def conv (F G : Weights) : Weights := fun f => F fun i => G fun j => f (i+j)

inductive Blocks : ℕ → ℕ → Weights → Prop where
  | atom (i d : ℕ) : Blocks (d*K^i) d (fun f => d*f i)
  | add {x y u v F G} : Blocks x u F → Blocks y v G →
      Blocks (x+y) (u+v) (fun f => F f + G f)

namespace Blocks
variable {x y u v : ℕ} {F G : Weights}

lemma empty : Blocks 0 0 (fun _ => 0) := by simpa using atom 0 0

lemma single (k d : ℕ) : Blocks (lump k d) d (fun f => d*f k) := by
  rw [lump,Nat.shiftLeft_eq,mul_comm k,pow_mul]
  exact atom k d

theorem mul (h : Blocks x u F) (g : Blocks y v G) : Blocks (x*y) (u*v) (conv F G) := by
  induction h with
  | atom i d =>
    induction g with
    | atom j e =>
      have a := atom (i+j) (d*e)
      unfold conv
      simp only [pow_add, Nat.cast_mul,mul_assoc] at a ⊢
      convert a using 1
      ring
    | add _ _ hl hr =>
      rw [mul_add, mul_add]
      unfold conv at *
      simp only [mul_add]
      exact hl.add hr
  | add _ _ hl hr =>
    rw [add_mul, add_mul]
    exact hl.add hr

lemma low (d : ℕ) : Blocks d d (fun f => d*f 0) := by simpa using atom 0 d

theorem split (h : Blocks x u F) :
    ∃ d y v G, Blocks y v G ∧ x = d + K*y ∧ u = d+v ∧
      ∀ f, F f = d*f 0 + G (fun k => f (k+1)) := by
  induction h with
  | atom i d =>
    cases i with
    | zero => exact ⟨d,0,0,_,empty, by simp, by simp, by simp⟩
    | succ i =>
      refine ⟨0,_,_,_,atom i d, ?_,by simp, by simp⟩
      rw [pow_succ]
      ring
  | add _ _ hl hr =>
    obtain ⟨d,y,v,G,h,e,r,q⟩ := hl
    obtain ⟨a,b,c,D,s,n,p,t⟩ := hr
    refine ⟨d+a,_,_,_,h.add s, ?_, ?_, ?_⟩
    · rw [e,n]
      ring
    · rw [r,p]
      ring
    · intro f
      simp only [q,t,Nat.cast_add]
      ring

lemma mass (h : Blocks x u F) : F (fun _ => 1) = u := by
  induction h with
  | atom => simp
  | add _ _ hl hr => simp [hl,hr]

lemma pos (h : Blocks x u F) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ F f := by
  induction h with
  | atom i d => exact mul_nonneg (Nat.cast_nonneg _) (hf _)
  | add _ _ hl hr => exact add_nonneg hl hr

lemma smul (h : Blocks x u F) (a : ℝ) (f : ℕ → ℝ) :
    F (fun i => a*f i) = a * F f := by
  induction h with
  | atom => ring
  | add _ _ hl hr => simp only [hl,hr,mul_add]

lemma residue (h : Blocks x u F) : x % (K-1) = u % (K-1) := by
  induction h with
  | atom i d =>
    have r : ∀ k : ℕ, d*K^k % (K-1) = d % (K-1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, show d*K^k*K = d*K^k + d*K^k*(K-1) from by
          conv => lhs; rhs; rw [show K = 1+(K-1) by decide]
          ring,
          Nat.add_mul_mod_self_right,ih]
    exact r i
  | add _ _ hl hr => rw [Nat.add_mod,hl,hr, ← Nat.add_mod]

end Blocks
end MIPStar.GapFormal.HalfGap.Binary
end

/-! sec:jet. All omitted low and high terms and every division remainder count as loss. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Binary.Blocks
variable {x u : ℕ} {F : Weights}

private theorem cropZero (h : Blocks x u F) (b : u ≤ S*S) (l : ℕ) :
    ∃ v G, Blocks (round x 0 l) v G ∧ ∀ f g : ℕ → ℝ, (∀ i, 0 ≤ f i) →
      (∀ i < l, g i ≤ f i) → S * G g ≤ F f := by
  induction l generalizing x u F with
  | zero =>
    refine ⟨0,fun _ => 0,?_,?_⟩
    · rw [round, show mask 0 = 0 by decide, Nat.and_zero]
      exact empty
    · intro f g hf _
      simpa using h.pos hf
  | succ l ih =>
    obtain ⟨d,y,v,G,hy,rfl,rfl,q⟩ := h.split
    obtain ⟨a,H,hH,p⟩ := ih hy (by omega)
    rw [round_digit l (by omega)]
    have up : Blocks (K*round y 0 l) a (fun f => H (fun i => f (i+1))) := by
      rw [mul_comm K]
      simpa [conv] using hH.mul (atom 1 1)
    refine ⟨_,_,(low (d/S)).add up,?_⟩
    intro f g hf hfg
    have w := p (fun i => f (i+1)) (fun i => g (i+1)) (fun i => hf _)
      (fun i hi => hfg _ (by omega))
    have t : (S:ℝ) * (↑(d/S) : ℝ) ≤ d := by exact_mod_cast Nat.mul_div_le d S
    have t' := mul_le_mul_of_nonneg_right t (hf 0)
    have h' := mul_le_mul_of_nonneg_left (hfg 0 (by omega)) (Nat.cast_nonneg (d/S) (α:=ℝ))
    simp only [q, mul_add]
    refine add_le_add ((mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg S)).trans ?_) w
    rw [← mul_assoc]
    exact t'

theorem crop (h : Blocks x u F) (b : u ≤ S*S) (o l : ℕ) :
    ∃ v G, Blocks (round x o l) v G ∧ ∀ f g : ℕ → ℝ, (∀ i, 0 ≤ f i) →
      (∀ i < l, g i ≤ f (o+i)) → S * G g ≤ F f := by
  induction o generalizing x u F with
  | zero => simpa only [zero_add] using cropZero h b l
  | succ o ih =>
    obtain ⟨d,y,v,G,hy,rfl,rfl,q⟩ := h.split
    have dk : d < K := lt_of_le_of_lt (show d ≤ S*S by omega) (by decide)
    rw [round_split,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ Kpos,
      Nat.div_eq_of_lt dk,zero_add, ← round_split]
    obtain ⟨a,H,hH,p⟩ := ih hy (by omega)
    refine ⟨a,H,hH,?_⟩
    intro f g hf hfg
    rw [q]
    exact (p (fun i => f (i+1)) g (fun i => hf _) (fun i hi => by
      simpa only [Nat.succ_add] using hfg i hi)).trans
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hf _)))

end MIPStar.GapFormal.HalfGap.Binary.Blocks
end

/-! sec:jet. Lower approximations as inequalities tested against arbitrary nonnegative costs. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Binary
variable {x y o p u : ℕ} {F G W V : Weights}

lemma Blocks.mono (h : Blocks x u F) {f g : ℕ → ℝ} (e : ∀ i, f i ≤ g i) :
    F f ≤ F g := by
  induction h with
  | atom i d => exact mul_le_mul_of_nonneg_left (e _) (Nat.cast_nonneg _)
  | add _ _ hl hr => exact add_le_add hl hr

def Lower (x o : ℕ) (W : Weights) : Prop :=
  ∃ u F, Blocks x u F ∧ ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) →
    F (fun i => f (o+i)) ≤ S * W f

lemma sr : (0 : ℝ) < S := by exact_mod_cast Spos

theorem Lower.mul (a : Lower x o W) (b : Lower y p V)
    (ha : W (fun _ => 1) = 1) (hb : V (fun _ => 1) = 1) (t l : ℕ) :
    ∃ u F, Blocks (round (x*y) t l) u F ∧ ∀ f g : ℕ → ℝ, (∀ i, 0 ≤ f i) →
      (∀ i < l, g i ≤ f (o+p+t+i)) → F g ≤ S * conv W V f := by
  obtain ⟨u,F,h,q⟩ := a
  obtain ⟨v,G,k,r⟩ := b
  have hu : u ≤ S := by
    have e := q (fun _ => 1) (fun _ => zero_le_one)
    rw [h.mass,ha,mul_one] at e
    exact_mod_cast e
  have hv : v ≤ S := by
    have e := r (fun _ => 1) (fun _ => zero_le_one)
    rw [k.mass,hb,mul_one] at e
    exact_mod_cast e
  obtain ⟨m,H,z,w⟩ := (h.mul k).crop (Nat.mul_le_mul hu hv) t l
  refine ⟨_,_,z,?_⟩
  intro f g hf hfg
  refine (mul_le_mul_iff_right₀ sr).mp ?_
  have vn (i : ℕ) : 0 ≤ V (fun j => f (i+j)) :=
    nonneg_of_mul_nonneg_right ((k.pos (f:=fun j => f (i+(p+j))) (fun _ => hf _)).trans
      (r (fun j => f (i+j)) (fun _ => hf _))) sr
  refine (w (fun i => f (o+p+i)) g (fun _ => hf _)
    (fun i hi => by simpa [add_assoc] using hfg i hi)).trans ?_
  unfold conv
  have b' := q (fun i => V (fun j => f (i+j))) vn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b' sr.le)
  rw [← h.smul]
  apply h.mono
  intro i
  simpa only [add_assoc,add_left_comm,add_comm] using
    r (fun j => f (o+i+j)) (fun _ => hf _)

end MIPStar.GapFormal.HalfGap.Binary
end

/-! sec:jet. Repeated squaring with an explicit offset and a final lower tail. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Binary
variable {x : ℕ} {W : Weights} {o l : ℕ → ℕ}

def repeatLaw (W : Weights) : ℕ → Weights
  | 0 => fun f => f 0
  | n+1 => conv W (repeatLaw W n)

lemma repeat_one (W : Weights) : repeatLaw W 1 = W := by
  funext f
  simp [repeatLaw,conv]

lemma repeat_add (W : Weights) (m n : ℕ) :
    repeatLaw W (m+n) = conv (repeatLaw W m) (repeatLaw W n) := by
  induction m with
  | zero => funext f; simp [repeatLaw,conv]
  | succ m ih =>
    funext f
    rw [Nat.succ_add,repeatLaw]
    have d : repeatLaw W (m+1) = conv W (repeatLaw W m) := by funext g; rw [repeatLaw]
    rw [d,ih]
    simp only [conv,add_assoc]

lemma repeat_mass (h : W (fun _ => 1) = 1) (n : ℕ) :
    repeatLaw W n (fun _ => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatLaw,conv,ih,h]

def Valid (o : ℕ → ℕ) := o 0 = 0 ∧ ∀ n : Fin 11, 2*o n ≤ o (n.val+1)

theorem Lower.powers (a : Lower x 0 W) (h : W (fun _ => 1) = 1) (ho : Valid o)
    (l : ℕ → ℕ) (n : ℕ) (hn : n ≤ 11) :
    Lower (power x o l n) (o n) (repeatLaw W (2^n)) := by
  induction n with
  | zero => rwa [power,ho.1,pow_zero,repeat_one]
  | succ n ih =>
    have b := ih (by omega)
    have e : 2*o n ≤ o (n+1) := ho.2 ⟨n,hn⟩
    have u := repeat_mass h (2^n)
    rw [power,pow_succ,mul_two,repeat_add]
    obtain ⟨v,F,p,q⟩ := b.mul b u u (o (n+1)-2*o n) (l (n+1))
    refine ⟨_,_,p,fun f hf => q _ _ hf ?_⟩
    intro i _
    rw [← two_mul,Nat.add_sub_of_le e]

def fit (cap : ℕ) (i : ℕ) : ℝ := if i ≤ cap then 1 else 0

theorem Lower.chain (a : Lower x 0 W) (h : W (fun _ => 1) = 1) (ho : Valid o)
    (l : ℕ → ℕ) (L : List ℕ) : ∀ c, (∀ i ∈ c::L, i ≤ 11) →
    Lower (Binary.chain x o l c L) (total o (c::L)) (repeatLaw W (total (2^·) (c::L))) := by
  induction L with
  | nil =>
    intro c hc
    have p := a.powers h ho l c (hc c (by simp))
    simpa [Binary.chain,total] using p
  | cons b L ih =>
    intro c hc
    have p := a.powers h ho l c (hc c (by simp))
    have q := ih b (fun i hi => hc i (List.mem_cons_of_mem _ hi))
    obtain ⟨v,F,r,s⟩ := p.mul q (repeat_mass h _) (repeat_mass h _) 0 ((c::b::L).map l).sum
    refine ⟨v,F,r,fun f hf => ?_⟩
    have z := s f (fun i => f (total o (c::b::L)+i)) hf (fun i _ => le_of_eq (by
      simp [total]))
    rw [← repeat_add] at z
    simpa only [total,List.map_cons,List.sum_cons] using z

theorem Lower.cdf (a : Lower x 0 W) (h : W (fun _ => 1) = 1) (ho : Valid o)
    (l : ℕ → ℕ) (cap : ℕ) :
    (good x o l cap : ℝ) ≤ S * repeatLaw W 2843 (fit cap) := by
  have b := a.powers h ho l 11 le_rfl
  have c := a.chain h ho l digits 9 (by decide)
  obtain ⟨v,F,p,q⟩ := b.mul c (repeat_mass h _) (repeat_mass h _) 0
    (cap+1-(o 11+total o (9::digits)))
  have z := q (fit cap) (fun _ => 1)
    (fun i => by unfold fit; split <;> simp)
    (fun i hi => by
      simp only [fit,if_pos (by omega : o 11+total o (9::digits)+0+i ≤ cap)]; exact le_rfl)
  rw [p.mass,← repeat_add] at z
  unfold good
  rw [p.residue]
  exact le_trans (Nat.cast_le.mpr (Nat.mod_le v _)) z

end MIPStar.GapFormal.HalfGap.Binary
end
