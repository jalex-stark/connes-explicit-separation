# Amplification to gap 1/2: write-ups

**Status, stated plainly.**

* **Lean theorems of this repository** (machine-checked): the 566 kB bound, `GapFormal.HalfGap.half_gap_bytes`; the 832 kB bound, `GapFormal.scale_price` and `GapFormal.scale_price_bytes`; the correlated repetition theorem, `GapFormal.correlated_power`; and the 31-bit-question existence theorem, `GapFormal.questions31`, which bounds the questions only (`GapFormal.questions31_answers` bounds the answers of the same game). Their exact statements are in the top-level [README](../../README.md).
* **Everything else in these PDFs is an unreviewed paper argument.** The PDFs were written by an AI system and checked only by other AI systems. Parameters were found by numerical search. Apart from the theorems above, only small arithmetic identities and conditional steps are checked in Lean. No person has reviewed them. In particular all other answer-length figures (for example "answers < 2^993 bits") and all total-communication figures below 566 kB are paper claims only; they are listed as such in [docs/UNPORTED.md](../../docs/UNPORTED.md).

The PDFs are copied from the development tree as of 2026-12-19.

| File | Contents |
|---|---|
| `subspace.pdf` ("Subspace inspection for comparison games", 18 pp.) | 31-bit construction: independent uniform 31-bit questions per player, commuting value 1, finite value ≤ 0.495 (answers < 2^10393 bits) or ≤ 0.4999 (answers < 2^993 bits); fixed-width amplification (Section 8). |
| `amplification.pdf` ("Short questions for a commuting-perfect game", 30 pp.) | 121-bit alternative with smaller answers (< 2^625 bits). |
| `communication.pdf` ("Four messages at half gap", 60 pp.) | Total-communication bounds (both questions and answers, both players); smallest bound in this PDF 13,467,400 bits ≈ 1.68 MB for finite value < 0.499942 (earlier: 14,533,858 bits ≈ 1.82 MB). Later, separate constructions (6,657,612 bits ≈ 832 kB, now Lean in this repo as `GapFormal.scale_price_bytes`, and 4,531,056 bits ≈ 566 kB, `GapFormal.HalfGap.half_gap_bytes`; smaller paper-only figures, see docs/UNPORTED.md) are not in this copy. |
