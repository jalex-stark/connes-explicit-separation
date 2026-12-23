import Connes.HalfGap.Base
import Connes.HalfGap.Game.Align
import Connes.HalfGap.Game.Dense
import Connes.HalfGap.Game.Limits
import Connes.HalfGap.Game.Risk
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Uses
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.WideCoarse

/-! Overlap and simultaneous intersection bounds for all 52,888,064 directions. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

def active (I : Index → Family) (t : Slot) := univ.filter fun j => t ∈ I j

structure Chart where
  slots : Index → Family
  card : ∀ j, (slots j).card = 20
  overlap : ∀ i j, i ≠ j → (slots i ∩ slots j).card ≤ 16
  bound : ∀ t, (active slots t).card ≤ 16527520
  joint : ∀ r : Family, 0 < r.card → r.card < 17 →
    17*(common slots r).card+r.card*17561558 ≤ 17*17560558

lemma single {I : Base → Family} (h : ∀ j, I j ∈ pool) (t : Slot) :
    (common (allShifts I) {t}).card = 16527520 := by
  rw [total]
  simp_rw [one_hit,fun j => (mem_pool _).mp (h j)]
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

lemma costs {I : Base → Family} (h : ∀ j, I j ∈ pool) (k : cost I ≤ tests.card)
    (r : Family) (hr : 0 < r.card) (le : r.card < 17) :
    17*(common (allShifts I) r).card+r.card*17561558 ≤ 17*17560558 := by
  by_cases b : r.card = 1
  · obtain ⟨t,rfl⟩ := card_eq_one.mp b
    rw [single h,card_singleton]
    norm_num
  by_cases low : r.card ≤ 3
  · obtain ⟨u,e,g⟩ := exists_subset_card_eq (show 2 ≤ r.card by omega)
    have d := decrease (allShifts I) e
    have v := control k (test_eq.mpr (Or.inl g))
    rw [cap,if_pos g,← total] at v
    omega
  · obtain ⟨u,e,g⟩ := exists_subset_card_eq (show 4 ≤ r.card by omega)
    have d := decrease (allShifts I) e
    have v := control k (test_eq.mpr (Or.inr g))
    rw [cap,if_neg (by omega),← total] at v
    omega

lemma disjoint_orbits {I : Base → Family} (h : ∀ j, Clean (I j))
    (f : Separated I) (i j : Index) (ne : i ≠ j) :
    (allShifts I i ∩ allShifts I j).card ≤ 16 := by
  rw [allShifts,allShifts,trans]
  by_cases e : (number i).1 = (number j).1
  · rw [e]
    refine h _ _ fun z => ne (number.injective (Prod.ext e ?_))
    have r := twice (number i).2 (number j).2
    rwa [z,add_zero] at r
  · exact f _ _ e _

theorem available : Nonempty Chart := by
  obtain ⟨I,h,hc,b,c⟩ := construct 826376 le_rfl
  refine ⟨allShifts I,fun j => ?_,disjoint_orbits hc b,fun t => ?_,costs h c⟩
  · rw [allShifts,shifted]
    exact (mem_pool _).mp (h _)
  · simpa only [common,singleton_subset_iff,active] using (single h t).le

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! A basis, its sum and zero form a balanced 20-element diagonal. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open ScalePrice.Incidence (digit)
open Connes.Dinur.BridgeFourier (exists_coordinate)
variable {F : Type} [Field F] [CharP F 2]

def occurrences (a : F) (b : ZMod 2) (d : Diag → F) :=
  univ.filter fun i => digit (a*d i) = b

def Balanced (d : Diag → F) := ∀ a : F, a ≠ 0 → ∀ b, 2 ≤ (occurrences a b d).card

lemma even_twice (y : Diag → ZMod 2) (h : ∑ i, y i = 0) (b : ZMod 2)
    (t : ∃ i, y i = b) : 2 ≤ (univ.filter fun i => y i = b).card := by
  obtain ⟨i,e⟩ := t
  let s := univ.filter fun i => y i = b
  have l : i ∈ s := mem_filter.mpr ⟨mem_univ _,e⟩
  have g : ∑ j ∈ s, (1:ZMod 2) = 0 := by
    have w (j : Diag) : (if y j = b then (1:ZMod 2) else 0) = y j+(1-b) :=
      (by decide : ∀ u v : ZMod 2, (if u=v then 1 else 0) = u+(1-v)) _ _
    unfold s
    rw [sum_filter]
    simp only [w,sum_add_distrib,h,sum_const,card_univ,Fintype.card_fin,zero_add]
    exact (by decide : ∀ a : ZMod 2, 20 • a = 0) _
  change 2 ≤ s.card
  have z := card_pos.mpr (show s.Nonempty from ⟨_,l⟩)
  by_contra! a
  rw [sum_const,show s.card = 1 by omega,one_smul] at g
  exact one_ne_zero g
variable [Algebra (ZMod 2) F]

lemma sees (e : ScalePrice.First.Frame F) {a : F} (h : a ≠ 0) :
    ∃ i, digit (a*e i) = 1 := by
  by_contra! n
  have k (i : Fin 18) : digit (a*e i) = 0 :=
    (ScalePrice.First.binary _).resolve_right (n i)
  have v : digit (a*a⁻¹) = 0 := by
    conv_lhs => rhs; rhs; rw [← e.sum_repr a⁻¹]
    simp only [digit,mul_sum,map_sum]
    apply sum_eq_zero
    intro i _
    rcases ScalePrice.First.binary (e.repr a⁻¹ i) with x|x
    · simp [x]
    · rw [x,one_smul]; exact k i
  simp [digit,h,(exists_coordinate F).choose_spec] at v

def order : Diag ≃ Option (Option (Fin 18)) :=
  Fintype.equivOfCardEq (by simp [Diag])

def extend (e : ScalePrice.First.Frame F) : Option (Option (Fin 18)) → F
  | none => 0
  | some none => ∑ i, e i
  | some (some i) => e i

omit [Algebra (ZMod 2) F] in
theorem balanced [Fintype F] (q : Fintype.card F = 2^18) : ∃ d : Diag → F, Balanced d := by
  letI := ZMod.algebra F 2
  let e := ScalePrice.First.frame q (F:=F)
  let d := extend e ∘ order
  have z : ∑ i, d i = 0 := by
    rw [show (∑ i, d i) = _ from order.sum_comp (extend e)]
    simp only [Fintype.sum_option,extend,ScalePrice.First.cancel]
  refine ⟨d,fun a ha b => even_twice (fun i => digit (a*d i)) ?_ b ?_⟩
  · simp only [digit,← map_sum,← mul_sum,z,mul_zero,map_zero]
  · rcases ScalePrice.First.binary b with rfl|rfl
    · exact ⟨order.symm none,by simp [d,extend,digit]⟩
    · obtain ⟨i,l⟩ := sees e ha
      exact ⟨order.symm (some (some i)),by simpa [d,extend] using l⟩

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! costpacked.tex. Conditional bias on the sampled axis. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal ScalePrice.Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable {F : Type} [Field F] [Fintype F] [CharP F 2]
local notation "U" => Draw.uniform
open ScalePrice.Incidence (flag digit sum_flag)

omit [Fintype F] in
/-- A balanced diagonal gives each bit probability at least two over 20 (sec:packed). -/
lemma min_count {d : Diag → F} (h : Balanced d) {a : F} (ha : a ≠ 0) (b : ZMod 2) :
    2/20 ≤ (U Diag).E (fun i => flag (digit (a*d i) = b)) := by
  have t : (2:ℝ) ≤ (occurrences a b d).card := by exact_mod_cast h a ha b
  unfold occurrences at t
  simp only [Draw.E,Draw.uniform,← mul_sum,Fintype.card_fin,Nat.cast_ofNat]
  rw [sum_flag _ (fun i => digit (a*d i) = b)]
  linarith only [t]

omit [Fintype F] in
/-- The absolute mean phase along the chosen axis is at most four over five (sec:packed). -/
lemma axis {d : Diag → F} (h : Balanced d) {a : F} (ha : a ≠ 0) :
    |(U Diag).E (fun i => phase (a*d i))| ≤ 4/5 := by
  have m (x : F) : phase x = 2*flag (digit x = 0)-1 ∧
      phase x = 1-2*flag (digit x = 1) := by
    change bsign (digit x) = _ ∧ bsign (digit x) = _
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (digit x) with e|e <;>
      norm_num [e,bsign,flag]
  rw [abs_le]
  constructor
  · simp only [fun x => (m x).1,Draw.sub,Draw.scale,Draw.const]
    linarith only [min_count h ha 0]
  · simp only [fun x => (m x).2,Draw.sub,Draw.scale,Draw.const]
    linarith only [min_count h ha 1]

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! Select a row basis and record the coefficients in it. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open Module
open ScalePrice.Incidence (expansion flag union yes no dep singular zero_mass)
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {r : ℕ}

abbrev Block := Fin 17

abbrev Rows (F : Type) (r : ℕ) := Fin r → Index → F

abbrev Code (F : Type) (r : ℕ) := Block → Fin r → F

def imageRow (a : Index → F) (w : Index → V) := ∑ j, a j • w j

def recover (b : Rows F r) (c : Code F r) (i : Block) : Index → F := ∑ k, c i k • b k

def BasisRows (c : Code F r) := ∀ k, ∃ i, c i = Pi.single k 1

lemma independent_rows (a : Block → Index → F) :
    ∃ (r : ℕ) (i : Fin r → Block), r ≤ 17 ∧ LinearIndependent F (a ∘ i) ∧
      Submodule.span F (Set.range (a ∘ i)) = Submodule.span F (Set.range a) := by
  obtain ⟨T,t,ht,h,b⟩ := exists_linearIndependent' F a
  letI := Fintype.ofInjective t ht
  let e := (Fintype.equivFin T).symm
  have l := Fintype.card_le_of_injective t ht
  rw [Fintype.card_fin] at l
  refine ⟨_,t ∘ e,l,b.comp e e.injective,?_⟩
  rw [← Function.comp_assoc,Set.range_comp,e.surjective.range_eq,Set.image_univ,h]

lemma factor (a : Block → Index → F) :
    ∃ (r : ℕ) (i : Fin r → Block) (c : Code F r),
      r ≤ 17 ∧ LinearIndependent F (a ∘ i) ∧ BasisRows c ∧ recover (a ∘ i) c = a := by
  obtain ⟨r,i,k,b,h⟩ := independent_rows a
  have x (j : Block) : a j ∈ Submodule.span F (Set.range (a ∘ i)) := by
    rw [h]
    exact Submodule.subset_span ⟨_,rfl⟩
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun F).mp (x j)
  refine ⟨r,i,c,k,b,?_,funext hc⟩
  intro t
  use i t
  have g : ∑ j, (Pi.single t 1 : Fin r → F) j • (a ∘ i) j = a (i t) := by
    simp [Pi.single_apply,ite_smul]
  exact funext (Fintype.linearIndependent_iffₛ.mp b _ _ ((hc _).trans g.symm))

lemma unpack (b : Rows F r) (c : Code F r) (i : Block) (w : Index → V) :
    imageRow (recover b c i) w = ∑ k, c i k • imageRow (b k) w := by
  simp only [imageRow,recover,sum_apply,Pi.smul_apply,Finset.sum_smul,
    smul_sum,smul_smul,smul_eq_mul]
  rw [sum_comm]

def affine (c : Code F r) : Prop := ∀ i, ∑ k, c i k = 1

lemma sum_one {b : Rows F r} {c : Code F r} {w : Index → V} {x : V} (hx : x ≠ 0)
    (a : ∀ i, imageRow (recover b c i) w = x)
    (d : ∀ k, imageRow (b k) w = x) : affine c := by
  intro i
  have h := a i
  rw [unpack] at h
  simp only [d,← Finset.sum_smul] at h
  apply sub_eq_zero.mp
  have m : ((∑ k, c i k) - 1) • x = 0 := by rw [sub_smul,h,one_smul,sub_self]
  exact (smul_eq_zero.mp m).resolve_right hx

lemma nonzero {c : Code F r} (h : affine c) (i : Block) :
    (univ.filter fun t => c i t ≠ 0).Nonempty := by
  by_contra l
  have e (t : Fin r) : c i t = 0 := by
    by_contra k
    exact l ⟨t,mem_filter.mpr ⟨mem_univ _,k⟩⟩
  have k := h i
  simp [e] at k

lemma many {c : Code F r} (h : affine c) (b : Rows F r)
    (k : ∃ i j, recover b c i ≠ recover b c j) : 2 ≤ r := by
  obtain ⟨i,j,e⟩ := k
  obtain ⟨t,_⟩ := nonzero h i
  by_contra! g
  have u (l : Block) : c l t = 1 := by
    rw [← h l]
    exact (sum_eq_single t (fun a _ ne => False.elim (ne (Fin.ext (by omega))))
      (fun m => False.elim (m (mem_univ _)))).symm
  have d : c i = c j := by
    funext a
    rw [show a=t from Fin.ext (by omega),u,u]
  exact e (by rw [recover,recover,d])

theorem split_rows (a : Block → Index → F) {w : Index → V} {x : V} (hx : x ≠ 0)
    (e : ∀ i, imageRow (a i) w = x) (k : ∃ i j, a i ≠ a j) :
    ∃ (r : ℕ) (b : Rows F r) (c : Code F r),
      2 ≤ r ∧ r ≤ 17 ∧ LinearIndependent F b ∧ BasisRows c ∧ affine c ∧
      recover b c = a ∧ ∀ k, imageRow (b k) w = x := by
  obtain ⟨r,i,c,le,l,f,t⟩ := factor a
  have d : ∀ k, imageRow ((a ∘ i) k) w = x := fun j => e (i j)
  have g := sum_one (c:=c) hx (by rw [t]; exact e) d
  exact ⟨r,a ∘ i,c,many g _ (by rw [t]; exact k),le,l,f,g,t,d⟩

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! Partition the rows by the last nonzero coefficient in a chosen basis. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open Module
open ScalePrice.Incidence (expansion flag union yes no dep singular zero_mass)
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {r : ℕ}
variable {c : Code F r} (p : Block ↪ Slot) (h : affine c)

def lead {c : Code F r} (h : affine c) (i : Block) := Finset.max' _ (nonzero h i)

lemma lead_nz (i : Block) : c i (lead h i) ≠ 0 :=
  (mem_filter.mp (max'_mem _ (nonzero h i))).2

lemma lead_high (i : Block) (t : Fin r) (k : c i t ≠ 0) : t ≤ lead h i :=
  le_max' _ t (mem_filter.mpr ⟨mem_univ _,k⟩)

lemma surject (b : BasisRows c) : Function.Surjective (lead h) := by
  intro k
  obtain ⟨i,e⟩ := b k
  refine ⟨i,?_⟩
  by_contra l
  have t := lead_nz h i
  rw [e,Pi.single_eq_of_ne l] at t
  exact t rfl

def region (k : Fin r) : Family := (univ.filter fun i => lead h i = k).image p

lemma region_size (k : Fin r) :
    (region p h k).card = (univ.filter fun i => lead h i = k).card :=
  card_image_of_injective _ p.injective

lemma region_sum : ∑ k, (region p h k).card = 17 := by
  have g (k : Fin r) : (region p h k).card = ∑ i, if lead h i = k then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,region_size]
  simp_rw [g]
  rw [sum_comm]
  simp [Block]

lemma region_bounds (b : BasisRows c) (hr : 2 ≤ r) (k : Fin r) :
    0 < (region p h k).card ∧ (region p h k).card < 17 := by
  have z (t : Fin r) : 0 < (region p h t).card := by
    obtain ⟨i,e⟩ := surject h b t
    rw [region_size]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  obtain ⟨j,hj⟩ : ∃ j : Fin r, j ≠ k := by
    by_cases t : k.val = 0
    · exact ⟨⟨1,by omega⟩,fun eq => by have := congrArg Fin.val eq; simp [t] at this⟩
    · exact ⟨⟨0,by omega⟩,fun eq => t (congrArg Fin.val eq.symm)⟩
  have g := add_sum_erase _ (fun t => (region p h t).card) (mem_univ k)
  rw [region_sum] at g
  have u := single_le_sum (f:=fun t => (region p h t).card) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hj,mem_univ _⟩)
  exact ⟨z _,(Nat.lt_add_of_pos_right ((z j).trans_le u)).trans_eq g⟩

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! Recover an omitted entry from the entries with smaller pivot index. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open Module
open ScalePrice.Incidence (expansion flag union yes no dep singular zero_mass)
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {r : ℕ}
variable {c : Code F r} (p : Block ↪ Slot) (h : affine c)
    (C : Chart)

def Supported (C : Chart) (p : Block ↪ Slot) (a : Block → Index → F) :=
  ∀ i j, p i ∉ C.slots j → a i j = 0

def Data (k : Fin r) := common C.slots (region p h k)

lemma cost_sum (b : BasisRows c) (hr : 2 ≤ r) :
    (∑ k, (Data p h C k).card)+17560558+1000 ≤ r*17560558 := by
  have m := sum_le_sum (s:=univ) fun k _ => C.joint (region p h k)
    (region_bounds p h b hr k).1 (region_bounds p h b hr k).2
  rw [sum_add_distrib,← mul_sum,← sum_mul,region_sum,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at m
  unfold Data
  omega

lemma absent {k : Fin r} {j : Index} (z : j ∉ Data p h C k) :
    ∃ i, lead h i = k ∧ p i ∉ C.slots j := by
  by_contra! b
  apply z
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact b i (mem_filter.mp hi).2

lemma earlier (b d : Rows F r) (f : Supported C p (recover b c))
    (g : Supported C p (recover d c)) (k : Fin r) (j : Index)
    (ne : j ∉ Data p h C k) (e : ∀ t, t < k → b t j = d t j) : b k j = d k j := by
  obtain ⟨i,hi,n⟩ := absent p h C ne
  have q := (f i j n).trans (g i j n).symm
  simp only [recover,sum_apply,Pi.smul_apply,smul_eq_mul] at q
  have w : ∀ t ∈ univ.erase k, c i t * b t j = c i t * d t j := by
    intro t ht
    by_cases u : c i t = 0
    · rw [u,zero_mul,zero_mul]
    · rw [e t (lt_of_le_of_ne ((lead_high h i t u).trans_eq hi) (mem_erase.mp ht).1)]
  rw [← add_sum_erase _ _ (mem_univ k),← add_sum_erase _ (fun t => c i t * d t j)
    (mem_univ k),sum_congr rfl w] at q
  exact mul_left_cancel₀ (hi ▸ lead_nz h i : c i k ≠ 0) (add_right_cancel q)

def Table (C : Chart) (p : Block ↪ Slot) (c : Code F r) :=
  { b : Rows F r // LinearIndependent F b ∧ Supported C p (recover b c) }

def readCells (b : Table C p c) : (Σ k, ↥(Data p h C k)) → F :=
  fun ij => b.val ij.1 ij.2.val

lemma unique : Function.Injective (readCells p h C) := by
  intro b d e
  apply Subtype.ext
  funext k j
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    by_cases m : j ∈ Data p h C k
    · exact congrFun e ⟨k,⟨j,m⟩⟩
    · exact earlier p h C _ _ b.property.2 d.property.2 k j m ih
variable [Fintype F]

instance : Fintype (Table C p c) := by unfold Table; infer_instance

lemma count_tables :
    Fintype.card (Table C p c) ≤ Fintype.card F ^ (∑ k, (Data p h C k).card) := by
  apply (Fintype.card_le_of_injective _ (unique p h C)).trans_eq
  rw [Fintype.card_fun,Fintype.card_sigma]
  simp only [Fintype.card_coe]

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! Pay for the free table entries when independent images agree. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open Module
open ScalePrice.Incidence (expansion flag union yes no dep singular zero_mass)
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {r : ℕ}
variable {c : Code F r} (p : Block ↪ Slot) (h : affine c)
    (C : Chart)

lemma price {q : ℝ} (hq : 1 ≤ q) {a : ℝ} {m : ℕ}
    (l : a ≤ q^m) (k : m + 17560558 + 1000 ≤ r*17560558) :
    a * (q^17560558 * ((q^17560558)^r)⁻¹) ≤ (q^1000)⁻¹ := by
  have t : 0 < q := lt_of_lt_of_le zero_lt_one hq
  refine (mul_le_mul_of_nonneg_right l (by positivity)).trans ?_
  rw [← mul_assoc,← pow_add,← pow_mul,Nat.mul_comm 17560558 r,
    ← div_eq_mul_inv,div_le_iff₀ (by positivity),← div_eq_inv_mul,
    le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ hq k
variable [Fintype F] [Fintype V]

omit [AddCommGroup V] [Module F V] in
include h in
lemma table_fee (m : Fintype.card V = Fintype.card F^17560558)
    (b : BasisRows c) (hr : 2 ≤ r) :
    (Fintype.card (Table C p c):ℝ) *
      (Fintype.card V*((Fintype.card V:ℝ)^r)⁻¹) ≤ ((Fintype.card F:ℝ)^1000)⁻¹ := by
  rw [m,Nat.cast_pow]
  exact price (by exact_mod_cast Fintype.card_pos (α:=F))
    (by exact_mod_cast count_tables p h C) (cost_sum p h C b hr)

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! Independent rows give uniform images under a random linear map. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open Module
open ScalePrice.Incidence (expansion flag union yes no dep singular zero_mass)
local notation "U" => Draw.uniform
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {r : ℕ}

def product (b : Rows F r) (w : Index → V) := fun k => imageRow (b k) w

lemma pivot {I : Type} [Fintype I] (b : Fin r → I → F) (a : LinearIndependent F b) (v : Fin r → F) :
    ∃ t : I → F, ∀ i, (∑ j, b i j*t j) = v i := by
  let N : Matrix (Fin r) I F := Matrix.of b
  have hN : LinearIndependent F N.row := a
  have full : Function.Surjective N.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact hN.rank_matrix
  obtain ⟨t,e⟩ := full v
  exact ⟨t,congrFun e⟩

lemma onto_vector (b : Rows F r) (a : LinearIndependent F b) :
    Function.Surjective (product (V:=V) b) := by
  intro z
  choose t ht using fun i => pivot b a (fun j => if j = i then 1 else 0)
  refine ⟨fun j => ∑ i, t i j • z i,?_⟩
  funext k
  simp only [product,imageRow,smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,ht,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,if_true]
variable [Fintype V]

lemma one_vector (b : Rows F r) (a : LinearIndependent F b) (v : V) :
    (U (Index → V)).E (fun w => flag (product b w = fun _ => v)) =
      ((Fintype.card V:ℝ)^r)⁻¹ := by
  have e (x y : Index → V) : product b (x+y) = product b x+product b y := by
    funext k
    simp only [product,imageRow,Pi.add_apply,smul_add,sum_add_distrib]
  rw [ScalePrice.Lists.push (product b) e (onto_vector b a)
    (fun y => flag (y = fun _ => v))]
  simp [Draw.E,Draw.uniform,flag]

lemma constant_prob (b : Rows F r) (a : LinearIndependent F b) :
    (U (Index → V)).E (fun w => flag (∃ x : V, ∀ k, imageRow (b k) w = x)) ≤
      Fintype.card V*((Fintype.card V:ℝ)^r)⁻¹ := by
  conv_rhs => lhs; rw [← card_univ (α:=V)]
  exact union univ _ (fun x w => product b w = fun _ => x)
    (fun _ ⟨x,e⟩ => ⟨x,mem_univ _,funext e⟩) (fun x _ => (one_vector b a x).le)

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! Union over ranks, coefficient matrices and tables for one ordered set of slots. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open Module
open ScalePrice.Incidence (expansion flag union yes no dep singular zero_mass)
local notation "U" => Draw.uniform
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {r : ℕ}
variable {c : Code F r} (p : Block ↪ Slot) (h : affine c)
    (C : Chart)

def defect (C : Chart) (p : Block ↪ Slot) (c : Code F r) (w : Index → V) :=
  2 ≤ r ∧ BasisRows c ∧ affine c ∧
  ∃ b : Table C p c, ∃ x : V, ∀ k, imageRow (b.val k) w = x

def fault (F : Type) [Field F] [Module F V] (C : Chart) (p : Block ↪ Slot) (w : Index → V) :=
  ∃ a : Block → Index → F, Supported C p a ∧ (∃ i j, a i ≠ a j) ∧
    ∃ x : V, x ≠ 0 ∧ ∀ i, imageRow (a i) w = x
variable [Fintype F] [Fintype V] (m : Fintype.card V = Fintype.card F^17560558)
include m

lemma defect_fee (c : Code F r) : (U (Index → V)).E (fun w => flag (defect C p c w)) ≤
    ((Fintype.card F:ℝ)^1000)⁻¹ := by
  by_cases k : 2 ≤ r ∧ BasisRows c ∧ affine c
  · refine le_trans ?_ (table_fee p k.2.2 C m k.2.1 k.1)
    conv_rhs => lhs; rw [← card_univ (α:=Table C p c)]
    refine union univ _ (fun b : Table C p c => fun w =>
      ∃ x : V, ∀ i, imageRow (b.val i) w = x) ?_ fun b _ => constant_prob b.val b.property.1
    exact fun w hw => by
      obtain ⟨b,t⟩ := hw.2.2.2
      exact ⟨b,mem_univ _,t⟩
  · have t (w : Index → V) : ¬defect C p c w := fun d => k ⟨d.1,d.2.1,d.2.2.1⟩
    simp only [fun w => no (t w),Draw.const]
    positivity

lemma for_rank (hr : r < 18) :
    (U (Index → V)).E (fun w => flag (∃ c : Code F r, defect C p c w)) ≤
      (Fintype.card F:ℝ)^289*((Fintype.card F:ℝ)^1000)⁻¹ := by
  have j := union univ (fun w : Index → V => ∃ c : Code F r, defect C p c w)
    (fun c => defect C p c) (fun _ ⟨c,t⟩ => ⟨c,mem_univ _,t⟩)
    (fun c _ => defect_fee p C m c)
  refine j.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_pow,← pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α:=F)) (by omega)

lemma for_slots :
    (U (Index → V)).E (fun w => flag (fault F C p w)) ≤
      18*((Fintype.card F:ℝ)^289*((Fintype.card F:ℝ)^1000)⁻¹) := by
  refine (union (range 18) _ (fun r w => ∃ c : Code F r, defect C p c w) ?_
    (fun r hr => for_rank p C m (mem_range.mp hr))).trans_eq (by rw [card_range]; norm_num)
  rintro w ⟨a,k,ne,x,z,u⟩
  obtain ⟨r,b,c,d,e,g,l,f,t,v⟩ := split_rows a z u ne
  exact ⟨r,mem_range.mpr (by omega),c,d,l,f,⟨b,g,by rw [t]; exact k⟩,x,v⟩

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! Bound the chance of a common nonzero image with different coefficient rows. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open Module
open ScalePrice.Incidence (expansion flag union yes no dep singular zero_mass)
local notation "U" => Draw.uniform
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {r : ℕ}
variable [Fintype F] [Fintype V] (q : Fintype.card F = 2^18)
    (m : Fintype.card V = Fintype.card F^17560558) (C : Chart)

lemma possible : Fintype.card (Block ↪ Slot) ≤ 64^17 := by
  have h : Function.Injective (fun e : Block ↪ Slot => (e : Block → Slot)) :=
    fun _ _ eq => Function.Embedding.ext (congrFun eq)
  exact (Fintype.card_le_of_injective _ h).trans_eq (by
    rw [Fintype.card_fun,Fintype.card_fin,card_slot])

lemma covers : (64:ℝ)^17*(18*((2^18)^289*((2^18)^1000)⁻¹)) ≤ 1/16 := by
  rw [show (64:ℝ)=2^6 by norm_num,← pow_mul,← pow_mul,← pow_mul,← mul_assoc,← mul_assoc,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  rw [mul_right_comm _ (18:ℝ),← pow_add,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left
    (by norm_num : (18:ℝ)*16 ≤ 2^9) (by positivity)) ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

lemma univ_union {I A : Type} [Fintype I] [Fintype A] [Nonempty A]
    (P : I → A → Prop) {z : ℝ} (h : ∀ i, (U A).E (fun a => flag (P i a)) ≤ z) :
    (U A).E (fun a => flag (∃ i, P i a)) ≤ Fintype.card I * z := by
  rw [← card_univ]
  exact union univ _ P (fun _ ⟨i,t⟩ => ⟨i,mem_univ _,t⟩) (fun i _ => h i)

include q m in
theorem simultaneous : (U (Index → V)).E (fun w => flag
    (∃ p, fault F C p w)) ≤ 1/16 := by
  refine (univ_union _ (fun p => for_slots p C m)).trans ?_
  rw [q,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ covers
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast possible) (by positivity)

end MIPStar.GapFormal.HalfGap.Incidence
end
