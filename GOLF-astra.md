# GapFormal golf • astra

Branch `golf/astra` starts at `4685e961`. The entry points are
`Connes.GapFormal.Headlines` and `Connes.GapFormal.Questions`. All twelve
theorems reported by the two check files are in scope, including the eight
additional statements in PORT.md. Keep both check files and the examples
in Headlines unchanged.

## Scorecard in progress

Count each local Lean module reachable by imports once, including the two
entry points. Exclude the external packages and the check scripts themselves.
Lines count LF bytes as in `wc -l`. The original closure counts the three
AgyGap modules. The current one no longer imports the extra seven-bit proof.

| Measure | Base | Working result |
| --- | ---: | ---: |
| Local modules | 3,358 | 2,123 |
| Local lines | 306,916 | 263,224 |
| Local bytes | 13,830,602 | 11,673,827 |
| GapFormal modules | 1,349 | 242 |
| GapFormal lines | 101,301 | 68,920 |
| GapFormal bytes | 4,487,811 | 2,877,282 |
| Fresh Lake build, both entries | 3h 29m 30s | pending |

## Work log

* 2026-12-20 23:24 UTC. Verified the starting revision and the nine pinned
  dependency revisions. The initial import audit finds ten modules (53,804
  bytes) reachable solely through non-headline imports of Headlines. Checking
  declaration reachability before further cuts. The earlier port build took
  2h00m including checks (heavy 1220-960f, 15.9 GB peak). Its largest numeric
  tables are CurveA/B/C and ProductRoots, together about 392 kB. Plan to
  measure a new baseline from the exact starting revision in a local clone,
  then compare the same commands in a clean clone of the final branch.
* Working files and raw build logs are private to `.local/astra/`. No
  changes planned to any shared dependency or the game definitions.

## Commits, remaining candidates and final checks

Pending. Checks will include both complete printed outputs and an axiom audit.

### Checkpoint at 23:30 UTC

* `49ae2f7` records the inventory. Smoke build `1220-d182` passed
  (`Connes.Dinur.BridgeFourier.Average`). Fresh baseline job `1220-26de` is
  running from `.local/astra/base`. Both timed builds use nine threads,
  the same local copy of the nine pinned dependencies and no project
  build products. Build time excludes the two check scripts.
* `6df88dc` removed ten unneeded modules and five imports from Headlines.
  These cover two older charge tables, terminal laws, allocation and endpoint
  proofs, and unused ramp moments. No other target imported them.
* `9f09f8d` kept the folded Meridian proof in AgyTicket for its sole importer,
  Dinur.SignalTicket, dropping two other profiles and the unused Ticket
  variant. The original Dinur ticket construction is untouched.
* `5316069` replaced all four stored root tables with one checked Newton
  recurrence, eliminating 4,439 lines net. The two auxiliary lower bounds
  are unchanged. The new calculation sets the integer scale to 10⁹, checks
  each proposed root by squaring, and propagates the final iterate by
  monotonicity. Job `1220-23b0` built CurveStep, CurveResult and ProductRoots
  in 3.2, 15 and 5.8 seconds respectively (module durations). The seven
  original modules sum to 172.8 seconds in the older port log. These sums
  are diagnostics only, not measurements of the end-to-end speedup.
* Current union 3,342 modules, 301,218 lines, 13,378,569 bytes. GapFormal
  alone 1,335 modules, 95,695 lines, 4,040,169 bytes. Next, audit proof
  reachability and break the 886-module chain of imports.

### Checkpoint at 23:43 UTC

* `50f623d` proves homogeneous repetition by specialization of the independent
  product theorem and drops the second induction, Test and old numerical
  corollaries. The heterogeneous proof already handles a constant family.
  Job `1220-62c5` passed through ProductSharp, Correlated, Schedules and Tables.
* `21d7a39` removes seventeen unused modules of Beam and Lumen estimates,
  preserving the play average, integer game encoding, vector refinements and
  the two charge inequalities still needed for ScalePrice.
* `879dcbb` removes four old slope certificates. The inspection fee proof
  still needs both secant certificates and the midpoint result. Focused
  rebuild of the changed dependencies submitted as `1220-8d3c`.
* The working union now has 3,311 modules, 297,193 lines and 13,177,032 bytes.
  GapFormal alone has 1,313 modules, 93,274 lines and 3,928,590 bytes.
  Baseline timing pending. Lean declaration profile `1220-ef91` shows
  significant time in repeated intermediate axiom prints, including 5.1 s
  for priceSecantD and 2.7 s for priceSecantE. Keep the public axiom checks.
* Outside scope, the import audit now leaves Dinur.{BeamCheck, BeamLimit,
  BeamRun, BeamTransfer, CountMesh, LumenCheck, LumenLimit, LumenRun, Rates}
  unused by the repository roots. These nine files are unchanged and need
  coordination for the repository-wide no-orphans inventory.

### Checkpoint at 23:52 UTC

* The incremental run caught two transitive dependencies. `1c57d3d` imports
  BridgeJoin.Predicate for Simulate and Samples for WidthLaw. The rerun
  `1220-6b95` passed both modules, Capped, PackedTable, SecantWidths,
  TrialWitness and the two product-code targets. ApplyMotion and TwoBudgets
  had already passed in the first run.
* `7df722b` shares the correlation, finite and commuting value proofs for
  the equal and three-fifths mixtures. Both game definitions retain their
  original formulas. An equality identifies the equal mixture with the
  general one at weight 1/2. Dropped the separate tensorization argument,
  which had no users. The current union has 3,300 modules, 296,801 lines
  and 13,162,440 bytes. GapFormal has 1,302 modules, 92,882 lines and
  3,913,998 bytes. The public statements and the axiom checks are intact.
* Testing a replacement of both remaining Bernstein coefficient tables by
  one determinant proof. The fresh baseline is still running.

### Checkpoint at 00:02 UTC on 21 December

* `b47bdf3` replaces both displaced-center coefficient tables with three
  boundary checks for a concave quadratic at fixed sum. Shares the interpolation
  argument with the midpoint proof. Net reduction of 714 lines. Profile
  `1220-2262` measured 0.4 s for the factorization and 1.2 s for the common
  price proof. Targeted build `1220-6095` passed Midpoint and Secants.
* `4bbfea2` and `e27d5f6` remove unused independent product and survival
  lemmas, replace the layer-entropy import of Readout by Entropy and combine
  19 related modules into six. The grouped build restored the needed monotonicity
  lemma and made BridgeJoin.Pair explicit. Run `1220-8b2e` passed the product
  targets, Correlated and Schedules. Run `1220-1d2d` passed TrialBound and TiltRate.
* `3a854a4` removes 2,680 intermediate axiom prints. Every one of the twelve
  public checks remains in Headlines, as well as the original Check scripts.
  The working tree now reaches 3,285 modules, 292,875 lines, 13,049,119 bytes.
  GapFormal contributes 1,287 modules, 88,956 lines and 3,800,677 bytes.
* Next, derive the Bernstein coefficients for the scale and fee comparisons
  inside Lean by clearing a positive denominator and normalizing. Then group
  related proofs by topic and prune unnecessary serial imports. Both are
  subject to a clean build and comparison of the public check output.

### Checkpoint at 00:14 UTC

* `2703d47` removes 40,351 bytes from the scale and Schur sign checks.
  The Schur coefficients are evaluations of the given quadratic form on
  the coordinate vectors and their sum. To prove positivity on [a,b],
  put x = (au+bv)/(u+v) with u = b−x and v = x−a. Clear the positive
  denominator and let ring normalization and positivity check the signs.
  The two endpoints are included. Isolated tests passed the interval
  helper (`1220-6d0b`), all five scale bounds and the general spectral
  bounds (`1220-4426`), and the repaired zero case (`1220-cd5e`).
  The first pass on the zero case lacked cap and an unfolding of shift.
  Full integration pending.
* `080f7793` groups 37 modules for affine codes and square measurements
  into 12. Removes the unused 588-bit corollary. Its initial stage and
  the intermediate 66-bit and 59-bit games remain. The early affine build
  `1220-fbbe` passed Advance and Charges. Still to check the Ticket step.
* `4745641` and `a2da64f` remove the homogeneous rejection telescope and
  several obsolete endpoint, readout and survival arguments, then group
  entropy, variance and conditional averaging by topic.
* `f662d99` lets the tangent point differ from the actual passing mass in
  the product proof. This covers every mask even if its mass is zero, and
  eliminates the second entropy proof. Also derive rejection regrouping
  from the linear payoff version. The coordinated rebuild `1220-203a`
  passed OneMask, FactorsRates, Schedules, Correlated and both product codes.
* Current import union 3,244 modules, 291,683 lines, 12,977,573 bytes.
  GapFormal alone 1,246 modules, 87,764 lines, 3,729,131 bytes. Baseline
  running. Profiling the format distribution and evaluating further
  deduplication of the constant-factor and dependent product proofs.

### Checkpoint at 00:26 UTC

* `a6608de` states the internal format profile directly as the four
  indicator averages. This removes a conversion in each direction. In
  isolated profiling the original profile_law proof took 14.27 s, the
  revised proof 0.23 s (`1220-b7f8`, shared machine). Profiler time for an
  axiom command can include waiting for asynchronous proofs. The isolated
  times are diagnostics only.
* `0ff92a5` specializes the independent product to a constant family for
  every use of homogeneous sampling, masking and erasure. Removed eight
  files, 525 net lines. The combined test of the inspection argument
  through Inspected.test passed without diagnostics (`1220-434e`).
* `ee8c8e3` puts the remaining nineteen inspection files in six modules.
  Product coins can start independently of the width calculation, and
  the linear estimate no longer waits on covariance. Incremental check
  `1220-aafc` in progress.
* Current import union 3,223 modules, 291,088 lines, 12,950,698 bytes,
  with 1,225 GapFormal modules, 87,169 lines and 3,702,256 bytes. A test
  with the first 580 or so compiled modules shows extensive accidental
  import chains. Next, use the kernel dependencies together with Lean's
  source references to separate independent arguments, then group files
  within those arguments. The original build continues under load.

### Checkpoint at 00:42 UTC

* The coordinated inspection, schedules, sharp product and correlation
  rebuild `1220-aafc` passed all targets including InspectionCap.
* `294b635` drops ten duplicate applications of the final packing theorem
  and inlines its one remaining use at scale_price_bytes. `58ad58f` removes
  the weak list-existence results implied by the exact prism list counts.
  `94893e1` removes the older separate table delivery, a frame specialization
  and unused quadratic mean corollaries.
* The standalone profiler run `1220-7e39` identified two searches for
  nonempty prompts in ReadGeometry and LocalRecovery that hit the typeclass
  heartbeat limit under profiling. Both original files passed in the
  baseline build. `e570bd0` supplies an explicit witness from the line
  constructor. The isolated ReadGeometry profile now succeeds (`1220-b379`).
* `211d517` replaces commuting-value attainment with a maximum on the
  closure of the finite probability tables. This suffices by continuity of
  both payoffs and Cartesian products. No realization of a limit as a
  commuting strategy is asserted. Derive mirror powers from independent
  products. Isolated combined test `1220-58ff` passed Games, Average,
  FactorsGame, Mirrors and LawMixture. The closure loses 9 upstream modules,
  including the anchoring and NPA imports.
* `032cd8e` uses the original Ticket bound of 2⁻²⁷⁶ on its 12,221 pairs.
  A strategy for the padded 128 × 128 game restricts to all these pairs,
  so at least a 2⁻²⁷⁷ gap survives. The quadratic power then meets exactly
  the 999/1000 rejection margin used in Arc.old_gap. This removes a
  stronger intermediate estimate of 1/200000 for the finite value, not
  required by any advertised theorem. The restriction argument and its
  numeric certificate passed in isolation (`1220-4f66`). Full integration
  with Ticket and the field construction is pending. This drops 105 local
  modules from the import union including the separate 270-bit proof.
* The earlier AgyTicket edit is now outside the union. Keep its source
  available to Dinur.SignalTicket and test them separately. The global
  inventory has 123 orphans at this checkpoint. Their removal involves
  modules outside astra's scope. Include a list or nonredundant roots at
  handoff. The working column above counts the current union, before the
  next round of import pruning and file grouping.


### Checkpoint at 00:54 UTC

* `331a69e` computes the physical price at a representative of each style.
  The other formats agree by reduction. The isolated physical_width proof
  went from 10.39 s to 1.03 s under profiling (`1220-a0f9`).
* `abb1e78` turns 16 files into six and starts the menu before the
  inspection proof. `ce2e742` groups 31 files into eight with scalar
  feasibility independent of operator estimates.
* The full revised scale certificate passed an isolated check against the
  original ScalePrimitive (`1220-f720`). This includes all four payment
  branches and slope nonnegativity. PricePositive had passed a similar
  isolated test (`1220-0fc8`).
* The chapter grouping below replaces 1,113 files with 168. Before and at
  each step I checked the import DAG and preservation of the original
  proof bodies in order within each new file, ignoring whitespace and
  relocated section references. All 12 public module paths stay in
  place. The longest GapFormal chain is now 158 files before detailed
  pruning, down from 886 in the original tree.
* The two-core check `1220-86b4` remained queued and I released that
  request after eight minutes. The one-core job `1220-8673` is building
  the changed branches through WireResult, Tuned, Advance, Charges,
  Schedules, Correlated, ProductCode and ProductSharp. The untouched
  baseline is still running separately.

| Commit | Files before → after | Grouped proofs |
| --- | ---: | --- |
| `6902eff` | 25 → 6 | Group active trial prices, detection and tariff tests |
| `83b3642` | 25 → 5 | Combine direct readout and coherent trace estimates |
| `3ad25e6` | 31 → 5 | Unify the tiling, stage and matrix event proof files |
| `11b3e37` | 23 → 6 | Combine address drift, sampler laws and conditional stage proofs |
| `7d69fa1` | 31 → 7 | Group local recovery and wire comparisons with their codecs |
| `9eb776c` | 32 → 6 | Co-locate covariance, rim inequalities and the plane sums |
| `f462851` | 19 → 5 | Group line integration, source realization and rim frequencies |
| `9253ab7` | 36 → 6 | Collect tile estimates, rank-one checks and prism deletion |
| `f8efb9a` | 51 → 6 | Group March comparisons, hidden slots and prism keys |
| `80592df` | 37 → 7 | Combine report bounds, conditional masks and geometric iteration |
| `27cc771` | 44 → 7 | Group spectral prices, channel lifting and pass estimates |
| `92ddc8a` | 50 → 8 | Group the Grove spectral, variance and active pair proofs |
| `28fd5f6` | 45 → 7 | Combine word transfer, charge and recovery estimates |
| `0501868` | 45 → 7 | Group ramp quadrature and isolate the scale certificate |
| `51b166b` | 34 → 5 | Co-locate block eigenspace, moment and prompt estimates |
| `9a7a440` | 52 → 7 | Group the flow optimization and stopping argument |
| `560e334` | 70 → 7 | Co-locate harmonic and raw-payoff estimates |
| `a1b79c6` | 28 → 7 | Group score control and remote decoder bounds |
| `23b9118` | 50 → 6 | Combine the mode, incident and inverse decoder proofs |
| `c194ee2` | 66 → 7 | Group the plane counting and wide-line arguments |
| `324e439` | 51 → 7 | Group wide recovery and the padded quadratic input |
| `6409f32` | 63 → 8 | Group first-power encoding and transcript recovery |
| `7bbb6e7` | 42 → 6 | Unify slot schedules, menu bank and gait comparisons |
| `a22cbdd` | 47 → 6 | Group folio, cast and second-stage verifier estimates |
| `1305a30` | 32 → 4 | Consolidate circuit banks, gates and input lookup |
| `3ae49fa` | 37 → 4 | Group wiring templates by their output operations |
| `f355710` | 41 → 4 | Co-locate references, binary encodings and source production |
| `b03923d` | 6 → 2 | Combine finite menu odds, tables and the trial bridge |

### Checkpoint at 01:04 UTC

* `fa7a177` evaluates the packed menu’s test matrix once in the weighted
  payment proof. Removed six hand-expanded column identities. The isolated
  old and new proofs passed in `1220-b75e` (8.87 s and 6.65 s wall time
  including imports). A separate rejected variant using simp directly on
  the pattern match hit the recursion limit. The chosen version uses dsimp.
* `1f8424e` uses the existing one-sided trace bound Ramp.integrate on the
  continuous difference between score and static cost. This avoids a second
  proof via polynomial approximation, the piecewise penalty potential and
  a secant calculation. Removed 1,059 lines net from GapFormal, plus three
  upstream imports from the closure. The isolated downstream RampReduction
  passed against RampDigest (`1220-8b99`).
* Current union 2,126 modules, 265,581 lines and 11,774,701 bytes. The
  12 source statements, scale_price_trial and the five displayed GapFormal
  definitions match the original verbatim, as do the examples in Headlines.
  Both checks, README, PORT and Game/Defs are byte identical. Baseline
  `1220-26de` and the integrated early chapters `1220-8673` still running.

### Checkpoint at 01:17 UTC

* `1220-8673` passed all eight early targets including WireResult, both
  product codes, Correlated and Schedules in 16m56s. This is an incremental
  build. The fresh baseline is past 10,750 of 11,383 Lake jobs.
* `2598cb8` generalizes Leakage.correct_cost over the measurement alphabet.
  The raw and seven-valued report proofs now use the same projection residual
  and squared-mean deduction. Integration check pending.
* `4c2e9c5` carries the exact tail bound through a single slot-packing proof.
  The byte theorem projects the result from scale_price_trials. A fully
  specialized first attempt hit recursion limits with the large cardinals.
  The chosen proof keeps sizes abstract until instantiation. PackedOnce
  and the independent power bound passed isolated checks.
* `422f86f` supplies one plane contraction with two checked sets of margins
  for degrees 14 and 459. The isolated plane, grid and locator proofs passed
  in `1220-d02a`. That batch also ran a separate Ticket test which exposed
  an instance problem.
* `7e53e17` uses proof constants and source references for the first 154
  modules available for import analysis. The longest chain inside GapFormal
  is now 129, down from 156 after the last cuts. All 245 modules remain in
  the union. First integrated test `1220-00d7` running. Further pruning and
  repairs pending.
* `87bbbb1` fixes the types of the inverse maps in the padded Ticket proof
  before applying the original summaries. The actual Ticket gap, mirrors,
  summary and total then passed together (`1220-cb77`).
* Working union 2,126 modules, 265,392 lines and 11,765,888 bytes. No
  headline changes. Both fresh timing measurements remain outstanding.

### Checkpoint at 01:25 UTC

* First integrated attempt `1220-00d7` passed Questions, TicketBlock and
  both new price branches. It exposed two missing imports after pruning.
  `ee205ba` removes an obsolete Moving namespace in ReplyCodec.
  `5389b26` makes PrismDelete stand alone with five Mathlib imports.
  An isolated run with the five imports passed in 7.25 s (`1220-1354`).
* CheckQuestions already passes on the working branch. The reported
  questions31 type matches the advertisement and uses only propext,
  Classical.choice and Quot.sound. This check ran first in `1220-2f0a`,
  which later rejected an exploratory smaller Prism import list.
* `6af26bb` shares the exact grid sum, stage transition, degree and
  coefficient proofs across the 18- and 153-coordinate transcripts.
  `1220-aa66` passed the codec, both sizes and the generalized sum-check.
  `5d36b93` gives the projective gate a variable collision rate and
  eliminates the duplicate raw proof. Isolated estimates passed (`1220-ea62`).
* Working union 2,126 modules, 265,117 lines and 11,754,767 bytes.
  Rerunning both targets as `1220-d377`. The baseline is over 10,900
  of 11,383 jobs. Next, audit the remaining proof dependencies.

### Checkpoint at 01:38 UTC

* Both import repairs now pass in the integrated build. The namespace
  audit caught two premature section endings in merged files. Commit
  `38e0ca9` repairs both. EnergyPrice and TraceResult have now passed.
* Job `1220-b9e1` found an expensive duplicated rewrite in RawPay
  (5.17 s) and profiled RecordResult, PrismKey, TicketStage and Questions.
  The last four each had no individual asynchronous proof above 0.6 s.
* Testing a shared compact maximum argument covering both insertion rates.
  The generalized stop test passed (`1220-e8de`), then the simultaneous
  scalar return bound passed (`1220-3c50`). A separate generalization of
  the active quadratic also passed in isolation (`1220-b586`). These
  drafts stay in scratch until all uses have been checked.
* The fresh baseline and the integrated build continue. The latter has
  passed the streamlined ramp proof, both block estimates and FlowStationary.

### Checkpoint at 01:44 UTC

* `89f5807` eliminates the second stopped-potential proof. The scalar
  return is proved at the larger multiplier and weakened by monotonicity.
  The two local tests then instantiate one compact maximum and transfer
  argument. This removes 262 lines across five files. Joint test
  `1220-04c5` passed in scratch, including both applications. Profiled
  trace return 0.26 s after spelling out the spectral arguments. Rewriting
  the coefficients explicitly also avoids a 36.6 s type conversion in
  an intermediate draft. Minor naming cleanup awaits the next build.
* `24effa0` resolves an ambiguity between HS.wrong and Leakage.wrong
  flagged by `1220-d377`. RawFloor now passes alone (`1220-a785`).
  `705e7e1` shares the stacked variance and completed-square estimates
  for the two active cutoffs. The ordinary variant passed in scratch,
  with the raw application due in the next integrated run.
* Partial dependency survey `1220-427f` covers 179 of 245 working
  modules. It identifies 41 likely unused helpers. Refresh after the
  integrated run to retain elaboration dependencies in the last modules.
  Working union 2,126 modules, 264,800 lines and 11,740,064 bytes.

### Checkpoint at 01:52 UTC

* `ba150bd` shares the two array-distance arguments and line gates,
  including the averaged variance and active inequality. The ordinary
  branch passed in `1220-8469`. Third integrated build `1220-cf43` has
  passed the generalized payments and both applications of the active
  inequality, through RawFloor and RawSides. RawPayment took 8.9 s in
  this run, down from 19 s in the preceding integrated run. The working
  union has 2,126 modules, 264,688 lines and 11,735,101 bytes.
* Pending scratch changes include a direct cubic-source argument that
  removes three adapter modules (trial test `1220-f695`) and a shared
  covariance argument (ordinary test `1220-0287`). The latter is now
  being checked against the second geometry. Baseline has passed
  11,200 of 11,383 targets. Neither timed build is complete yet.

### Checkpoint at 02:02 UTC

* Third integrated run is through EncodingBlocks, with no new failures.
  Both check scripts, Game/Defs, README and PORT still match the base
  byte-for-byte. All twelve checked statements still match in place.
* The shared covariance draft passed on both geometries (`1220-c7f1`,
  11 concatenated modules). This profile also showed a 4.90 s
  relative-primality proof. Mathlib's `IsRelPrime.of_map` brings it
  down to 0.22 s. A single degree argument for either coefficient
  reduces another 2.95 s to 1.42 s (`1220-e8eb`). Spelling out the
  transpose rewrite takes shift_star from 6.59 s below the profiler's
  50 ms threshold (`1220-0db0`). These scratch improvements are queued
  for the next integration after the current full dependency audit.
* ScaleCertificate remains one of the slowest modules. An exploratory
  linear program found a 12-term degree-13 polynomial with fewer
  subdivisions. Each Bernstein coefficient passes a separate exact
  rational check (`1220-cf13`). The Lean proof still needs timing.

### Checkpoint at 02:10 UTC

* The third incremental build passed both targets at `ba150bd`
  (`1220-cf43`). Both standalone checks passed at that source revision
  (`1220-2870`), with one and eleven axiom reports respectively, all
  restricted to the allowed three. This is an intermediate result.
* `258a8dc` removed 113 unreachable declarations, including two instances,
  from 61 files. Every nonempty file had a use. The audit used both the
  kernel constant graph and the references in the elaboration metadata.
* `1692685` shared the covariance proof between both decoding geometries.
  `7c3e90c` made both transpose calculations explicit. `7d6524d` used
  the coprime map lemma and one common degree bound for the two variables.
* `69fb7d1` stored the polynomial and derivative together and checked the
  degree-13 candidate on eight subintervals. Both candidate proofs passed
  (`1220-c1f9`). The 12-term choice used 16.58 user seconds against 18.39
  for the 13-term alternative. Neither uses executable certificate checks.
* `f906d18` applied the score and harmonic bounds directly, bypassing
  CollisionResult, SortedResult, StaticResult and the LocalTrace adapter.
  `84da36a` trimmed unused local notation and explicit open lists.
* The next full incremental build is `1220-2bdf`. Further work includes
  pruning imports from the refreshed graph and testing the last few
  slow modules before the clean clone run.

### Checkpoint at 02:23 UTC

* `e759d17` completes the cut in ApplyMotion and TwoBudgets. Two private
  calculations and an unused Rate structure depended on obsolete motion
  estimates. Both files have rebuilt in `1220-2bdf`.
* A separate audit of module imports suggests shortening the longest
  GapFormal path to about 109 files before consolidation. I have a draft
  partition into 122 files and am checking which groupings would delay
  independent work. The current source still has 242 files.
* The profile with full tactic traces for PacketLayout exceeded the 3 GB
  request (`1220-7476`). A lighter profiler is queued (`1220-a0b8`).
  Pending proofs include one common incidence-to-recovery argument for
  both decoders and an average of the plane bound over translations.
  The unedited baseline has reached 11,305 of 11,383 targets.

### Checkpoint at 02:36 UTC

* The lighter timing run (`1220-a0b8`) showed that the terminal proof
  bodies are cheap. Imports cost 32.1 of 34.11 seconds in PacketLayout
  and 33.9 of 35.62 seconds in ScalePrice. FeedResult spent 18.8 seconds
  in simp, and EncodingBlocks spent 16.7 seconds inferring instances.
  These are individual cold process timings under concurrent load.
* The expensive Ticket loss proof is needed to certify the particular
  two-bit verifier. The draft proof packages the gap with the bit tests
  and only selects that verifier in ScalePrice. Ticket itself involves
  142 local modules, TicketGame 1,757. Testing in `1220-dd93`.
* The first common decoder proof needed a targeted rewrite. The revised
  proof, shared grid argument and early decoder imports are in
  `1220-cc8b`. These are isolated tests. Nothing from them has been
  included in the counts above.
* Baseline is past 11,330 of 11,383 targets. The incremental run is
  through the first rim estimates, with no errors so far. The revised
  import graph and the fresh clone still require verification.

### Checkpoint at 02:55 UTC

* Baseline job `1220-26de` passed at the original revision. The build ran
  from 23:25:07 to 02:54:37 UTC (12,570 seconds for 11,383 jobs). The
  nine-thread job used 16.3 GB peak and 2.5 cores on average. The
  standalone checks took 14 and 38 seconds respectively. Both outputs
  exactly match the previous successful integrated check (`1220-2870`).
* All 3,358 local modules have fresh build timings. The median of the
  1,349 original GapFormal jobs is 8.9 seconds. Slowest are CircuitSplit
  (63), WiringWords (62), CircuitParallel (60), RampEulerError (59),
  RampApproximation (58) and WiringChoose (58). The ramp lemmas were
  superseded by the one-sided integral. The circuit dependencies are
  being separated from the large Ticket proof to save import time.
* The revised build has passed GroveRecovery. Queued tests also cover
  the common motion charge and removal of duplicate zero-counting proofs
  (`1220-eca8`), and a common sorted-rank argument for both decoder
  geometries (`1220-d5ce`). The latter allows an explicit slack in the
  averaged signed inequality to accommodate both collision rates.

### Checkpoint at 03:06 UTC

* `ec389f7` fixes a dependency exposed by testing the polynomial kernel
  using Mathlib alone. The swap proof had referred to a removed helper.
  Now it applies natDegree_mul directly. The isolated Mathlib test and
  the integrated plane modules pass. Dinur.SignalTicket also passed in a
  separate clone, rebuilding the compact AgyTicket from source with the
  baseline upstream caches (`1220-2c7f`).
* In the trial run `1220-a375` the common rank proof with the shared
  moment and grid arguments passed in 35.45 s, importing only LocalLines
  and Mathlib. The small projection proof of expose_eq passed in 1.18 s
  including a timing marker. Two issues in the new common measurement
  proof were then fixed. Both the chart and raw tests passed in
  `1220-2058`. These jobs tested multiple variants and did not pass as a
  whole. The tests of the late Ticket specialization passed in
  `1220-dd93` and the motion and zero-count tests passed in `1220-eca8`.
* With Elab.async off and identical timing markers, two local Module
  instances for Board and Query lowered retired instructions for the
  EncodingBlocks process from 319.3 to 286.3 billion. Seven local
  instances performed similarly. The SlotPower numerical iterate alone
  took 10.5 s of type checking. Testing the recurrence separately.
* The running build has reached QuadSecond. The above experiments are
  staged in private scratch pending full integration. The table counts
  only committed Lean changes.
