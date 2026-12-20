import Connes.GapFormal.AdjacentWords

/-! Dinur/paper/costdirections.tex eq:capacity. Integer certificate
for the prefix sum recursion in costterminal.tex with n=18, d=14.
Each row is checked by the kernel against the preceding one. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

namespace Adjacent

/-- Read a proposed count from the finite row, using zero outside it (eq:capacity). -/
def value (v : List ℕ) (i : ℕ) := v[i]?.getD 0
/-- Certificate for every possible initial bound at the given length (eq:capacity). -/
def Row (n : ℕ) (v : List ℕ) := ∀ i : Fin 15, size n i.val = value v i.val

/-- Verify the next table row by the prefix-sum recurrence (eq:capacity). -/
lemma advance {n : ℕ} {u v : List ℕ} (h : Row n u)
    (k : ∀ i : Fin 15, value v i.val =
      (if i.val = 0 then 0 else value v (i.val-1))+value u (14-i.val)) :
    Row (n+1) v := by
  intro m
  have o (j : ℕ) (hj : j ≤ 14) : size n j = value u j := h ⟨j,by omega⟩
  suffices ∀ j : ℕ, j ≤ 14 → size (n+1) j = value v j from this m.val (by omega)
  intro j hj
  have t := k ⟨j,by omega⟩
  dsimp only at t
  induction j with
  | zero => simpa [step n hj,t] using o 14 le_rfl
  | succ j ih =>
    have hj' : j ≤ 14 := by omega
    specialize ih hj' (k ⟨j,by omega⟩)
    rw [step n hj'] at ih
    rw [step n hj,sum_range_succ,ih,t,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      o _ (by omega)]

/-- Proposed vector of prefix counts at depth 0 (eq:capacity). -/
private def v0 : List ℕ :=
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

/-- Proposed vector of prefix counts at depth 1 (eq:capacity). -/
private def v1 : List ℕ :=
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

/-- Proposed vector of prefix counts at depth 2 (eq:capacity). -/
private def v2 : List ℕ :=
  [15,29,42,54,65,75,84,92,99,105,110,114,117,119,120]

/-- Proposed vector of prefix counts at depth 3 (eq:capacity). -/
private def v3 : List ℕ :=
  [120,239,356,470,580,685,784,876,960,1035,1100,1154,1196,1225,1240]

/-- Proposed vector of prefix counts at depth 4 (eq:capacity). -/
private def v4 : List ℕ :=
  [1240,2465,3661,4815,5915,6950,7910,8786,9570,10255,10835,11305,11661,11900,12020]

/-- Proposed vector of prefix counts at depth 5 (eq:capacity). -/
private def v5 : List ℕ :=
  [12020,23920,35581,46886,57721,67976,77546,86332,94242,101192,107107,111922,115583,118048,
   119288]

/-- Proposed vector of prefix counts at depth 6 (eq:capacity). -/
private def v6 : List ℕ :=
  [119288,237336,352919,464841,571948,673140,767382,853714,931260,999236,1056957,1103843,
   1139424,1163344,1175364]

/-- Proposed vector of prefix counts at depth 7 (eq:capacity). -/
private def v7 : List ℕ :=
  [1175364,2338708,3478132,4581975,5638932,6638168,7569428,8423142,9190524,9863664,10435612,
   10900453,11253372,11490708,11609996]

/-- Proposed vector of prefix counts at depth 8 (eq:capacity). -/
private def v8 : List ℕ :=
  [11609996,23100704,34354076,45254529,55690141,65553805,74744329,83167471,90736899,97375067,
   103013999,107595974,111074106,113412814,114588178]

/-- Proposed vector of prefix counts at depth 9 (eq:capacity). -/
private def v9 : List ℕ :=
  [114588178,228000992,339075098,446671072,549685071,647060138,737797037,820964508,895708837,
   961262642,1016952783,1062207312,1096561388,1119662092,1131272088]

/-- Proposed vector of prefix counts at depth 10 (eq:capacity). -/
private def v10 : List ℕ :=
  [1131272088,2250934180,3347495568,4409702880,5426655663,6387918305,7283627142,8104591650,
   8842388687,9489448825,10039133896,10485804968,10824880066,11052881058,11167469236]

/-- Proposed vector of prefix counts at depth 11 (eq:capacity). -/
private def v11 : List ℕ :=
  [11167469236,22220350294,33045230360,43531035328,53570169224,63059618049,71902006736,
   80006598386,87290225528,93678143833,99104799496,103514502376,106861997944,109112932124,
   110244204212]

/-- Proposed vector of prefix counts at depth 12 (eq:capacity). -/
private def v12 : List ℕ :=
  [110244204212,219357136336,326219134280,429733636656,528838436152,622516579985,709806805513,
   789813403899,861715410635,924775028684,978345197908,1021876233236,1054921463596,
   1077141813890,1088309283126]

/-- Proposed vector of prefix counts at depth 13 (eq:capacity). -/
private def v13 : List ℕ :=
  [1088309283126,2165451097016,3220372560612,4242248793848,5220593991756,6145369020440,
   7007084431075,7796897834974,8506704640487,9129221220472,9658059656624,10087793293280,
   10414012427560,10633369563896,10743613768108]

/-- Proposed vector of prefix counts at depth 14 (eq:capacity). -/
private def v14 : List ℕ :=
  [10743613768108,21376983332004,31790995759564,41878789052844,51536848709468,60666069929940,
   69172774570427,76969672405401,83976756836476,90122125856916,95342719848672,99584968642520,
   102805341203132,104970792300148,106059101583274]

/-- Proposed vector of prefix counts at depth 15 (eq:capacity). -/
private def v15 : List ℕ :=
  [106059101583274,211029893883422,313835235086554,413420203729074,508762923577746,
   598885049434662,682861806271138,759831478676539,829004253246966,889670323176906,
   941207171886374,983085960939218,1014876956698782,1036253940030786,1046997553798894]

/-- Proposed vector of prefix counts at depth 16 (eq:capacity). -/
private def v16 : List ℕ :=
  [1046997553798894,2083251493829680,3098128450528462,4081214411467680,5022421583354054,
   5912091906530960,6741096159777926,7500927638454465,8183789444725603,8782674494160265,
   9291437417738011,9704857621467085,10018692856553639,10229722750437061,10335781852020335]

/-- Proposed vector of prefix counts at depth 17 (eq:capacity). -/
private def v17 : List ℕ :=
  [10335781852020335,20565504602457396,30584197459011035,40289055080478120,49580492498216131,
   58363166992376396,66546956437101999,74047884075556464,80788980235334390,86701072141865350,
   91723493725219404,95804708136687084,98902836587215546,100986088081045226,102033085634844120]

/-- Proposed vector of prefix counts at depth 18 (eq:capacity). -/
private def v18 : List ℕ :=
  [102033085634844120,203019173715889346,301922010303104892,397726718439791976,
   489450212165011380,576151284306876730,656940264542211120,730988148617767584,
   797535105054869583,855898272047245979,905478764545462110,945767819625940230,
   976352017084951265,996917521687408661,1007253303539428996]

/-- The first vector gives the initial prefix counts (eq:capacity). -/
private lemma row0 : Row 0 v0 := by
  intro i
  rw [initial]
  revert i
  decide +kernel

/-- Verify the prefix recurrence at depth 1 (eq:capacity). -/
private lemma row1 : Row 1 v1 :=
  advance row0 (by decide +kernel)

/-- Verify the prefix recurrence at depth 2 (eq:capacity). -/
private lemma row2 : Row 2 v2 :=
  advance row1 (by decide +kernel)

/-- Verify the prefix recurrence at depth 3 (eq:capacity). -/
private lemma row3 : Row 3 v3 :=
  advance row2 (by decide +kernel)

/-- Verify the prefix recurrence at depth 4 (eq:capacity). -/
private lemma row4 : Row 4 v4 :=
  advance row3 (by decide +kernel)

/-- Verify the prefix recurrence at depth 5 (eq:capacity). -/
private lemma row5 : Row 5 v5 :=
  advance row4 (by decide +kernel)

/-- Verify the prefix recurrence at depth 6 (eq:capacity). -/
private lemma row6 : Row 6 v6 :=
  advance row5 (by decide +kernel)

/-- Verify the prefix recurrence at depth 7 (eq:capacity). -/
private lemma row7 : Row 7 v7 :=
  advance row6 (by decide +kernel)

/-- Verify the prefix recurrence at depth 8 (eq:capacity). -/
private lemma row8 : Row 8 v8 :=
  advance row7 (by decide +kernel)

/-- Verify the prefix recurrence at depth 9 (eq:capacity). -/
private lemma row9 : Row 9 v9 :=
  advance row8 (by decide +kernel)

/-- Verify the prefix recurrence at depth 10 (eq:capacity). -/
private lemma row10 : Row 10 v10 :=
  advance row9 (by decide +kernel)

/-- Verify the prefix recurrence at depth 11 (eq:capacity). -/
private lemma row11 : Row 11 v11 :=
  advance row10 (by decide +kernel)

/-- Verify the prefix recurrence at depth 12 (eq:capacity). -/
private lemma row12 : Row 12 v12 :=
  advance row11 (by decide +kernel)

/-- Verify the prefix recurrence at depth 13 (eq:capacity). -/
private lemma row13 : Row 13 v13 :=
  advance row12 (by decide +kernel)

/-- Verify the prefix recurrence at depth 14 (eq:capacity). -/
private lemma row14 : Row 14 v14 :=
  advance row13 (by decide +kernel)

/-- Verify the prefix recurrence at depth 15 (eq:capacity). -/
private lemma row15 : Row 15 v15 :=
  advance row14 (by decide +kernel)

/-- Verify the prefix recurrence at depth 16 (eq:capacity). -/
private lemma row16 : Row 16 v16 :=
  advance row15 (by decide +kernel)

/-- Verify the prefix recurrence at depth 17 (eq:capacity). -/
private lemma row17 : Row 17 v17 :=
  advance row16 (by decide +kernel)

/-- Verify the prefix recurrence at depth 18 (eq:capacity). -/
private lemma row18 : Row 18 v18 :=
  advance row17 (by decide +kernel)

/-- Exact cardinality of the length-eighteen exponent set (eq:capacity). -/
theorem count : Fintype.card (Words 18 14) = 1007253303539428996 :=
  (row18 14).trans (by decide)

end Adjacent
#print axioms Adjacent.advance
#print axioms Adjacent.count
end MIPStar.GapFormal.ScalePrice.Codes
