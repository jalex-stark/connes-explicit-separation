# GapFormal golf • astra

Branch `golf/astra` starts at `4685e961`. The entry points are
`Connes.GapFormal.Headlines` and `Connes.GapFormal.Questions`. All twelve
theorems reported by the two check files are in scope, including the eight
additional statements in PORT.md. Keep both check files and the examples
in Headlines unchanged.

## Scorecard in progress

Count each local Lean module reachable by imports once, including the two
entry points. Exclude the external packages and the check scripts themselves.
Lines count LF bytes as in `wc -l`. The two AgyGap imports and their entry
point are counted in the full closure.

| Measure | Base | Working result |
| --- | ---: | ---: |
| Local modules | 3,358 | pending |
| Local lines | 306,916 | pending |
| Local bytes | 13,830,602 | pending |
| GapFormal modules | 1,349 | pending |
| GapFormal lines | 101,301 | pending |
| GapFormal bytes | 4,487,811 | pending |
| Fresh Lake build, both entries | pending | pending |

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
