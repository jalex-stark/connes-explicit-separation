import Connes.GapFormal.PrismTriple

/-! Dinur/paper/costreuse.tex. Concatenate the lists and recover the
pair distribution by expanding an arbitrary function in indicators. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Alphabet of the 29-bit block tag (sec:reuse). -/
abbrev Tag := Fin (2^29)

/-- Weighted list family with the prescribed ordered-pair counts and tag capacity (sec:reuse). -/
structure Tickets where
  T : Type
  [enum : Fintype T]
  fits : Fintype.card T ≤ Fintype.card Tag
  w : T → ℕ
  L : T → Row
  counts : ∀ x y, ∑ i, (w i:ℝ)*off (L i) x y = if x = y then 288 else 208

attribute [instance] Tickets.enum

/-- The total number of distinct list indices fits in the tag alphabet (sec:reuse). -/
lemma total_size {B : Type} [Fintype B] (c n : B → ℕ)
    (k : ∀ b, n b ≤ 1+10*c b) (u : Fintype.card B = 520635858)
    (h : ∑ b, c b ≤ 214488) : ∑ b, n b ≤ 2^29 := by
  refine (sum_le_sum fun b _ => k b).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,u,smul_eq_mul,← Finset.mul_sum]
  have e := Nat.mul_le_mul_left 10 h
  omega

/-- The home block contributes four entries instead of the 91 allowed by the
linear upper bound. All other blocks meet that bound (sec:reuse). -/
lemma adjusted (b : Block) :
    listCount (lost b) + (if b = home then 87 else 0) = 1 + 10*lost b := by
  by_cases e : b = home
  · subst b
    rw [home_loss,if_pos rfl]
    decide
  · have v : lost b ≠ 9 := by have := other_loss e; omega
    rw [if_neg e,listCount,if_neg v,add_zero]

/-- The correction in sec:reuse is paid on just one member of the family. -/
private lemma single_correction {B : Type} [Fintype B] [DecidableEq B] (x : B) :
    (∑ b, if b = x then 87 else 0 : ℕ) = 87 := by
  simp

/-- Sum the local counts in sec:reuse before specializing to the large block type. -/
private lemma ticket_sum {B : Type} [Fintype B] [DecidableEq B] (x : B) (c n : B → ℕ)
    (h : ∀ b, n b + (if b = x then 87 else 0) = 1+10*c b)
    (u : Fintype.card B = 520635858) (k : ∑ b, c b = 214488) :
    ∑ b, n b = 522780651 := by
  have e : (∑ b, (n b + if b = x then 87 else 0)) =
      ∑ b, (1 + 10*c b) := sum_congr rfl (fun b _ => h b)
  rw [sum_add_distrib,sum_add_distrib,single_correction x,
    sum_const,card_univ,u,smul_eq_mul,← Finset.mul_sum,k] at e
  omega

/-- The exact number of indices before padding to the 29-bit alphabet (sec:reuse). -/
theorem tag_count : ∑ b, listCount (lost b) = 522780651 :=
  ticket_sum home lost (fun b => listCount (lost b)) adjusted size budget_eq

/-- The lists realizing the joint law have the advertised number of indices (sec:reuse). -/
theorem exact_tickets : ∃ t : Tickets, Fintype.card t.T = 522780651 := by
  have h := lists_exact
  unfold Listings at h
  choose w L e using h
  let T := Σ b, Fin (listCount (lost b))
  have card : Fintype.card T = 522780651 := by
    simp only [T,Fintype.card_sigma,Fintype.card_fin,tag_count]
  have fit : Fintype.card T ≤ Fintype.card Tag := by
    rw [card,Fintype.card_fin]
    decide
  have counts (x y : Survivor) :
      (∑ i : T, (w i.1 i.2 : ℝ)*off (L i.1 i.2) x y) = if x = y then 288 else 208 := by
    rw [Fintype.sum_sigma]
    exact (sum_congr rfl fun i _ => e i x y).trans (aggregate x y)
  exact ⟨⟨T,fit,fun i => w i.1 i.2,fun i => L i.1 i.2,counts⟩,card⟩

/-- Concatenate the local families and sum their pair counts (sec:reuse). -/
theorem exists_tickets : Nonempty Tickets := by
  obtain ⟨t,_⟩ := exact_tickets
  exact ⟨t⟩

#print axioms tag_count
#print axioms exact_tickets
#print axioms exists_tickets
end MIPStar.GapFormal.ScalePrice.Prism
