# Verification record

24 December 2026 · Private review copy

Lean verifies exact decomposition for every integer $k\ge (n-1)n!$ in every positive rank, including overlapping input bases. It also verifies the rational residual criterion with all subset tests. The proposed polynomial threshold and the additive bound remain unverified.

**40 axiom checks and 12 modules replayed** with Lean 4.36.0. The allowlist contains only propext, Classical.choice and Quot.sound. Allocation and the six Packing modules come from the private packing development at `2bbdb677aeb05ddf0a846fa80dfefc2f701d690e`, with the fractional construction specialized to rational arithmetic. The proof tests every subset. The reduction to flats of tight pieces remains outside its scope.

The factorial threshold follows from the exchange walk and the pair identity. The period-to-threshold conversion in `Repetition.extendPeriod` works with any feasible positive multiplicity $d$. It gives all $k\ge n(n-1)d$ without divisibility. This argument is independent of the manuscript's rounding estimate.

The separate `Repetition.reserveAndRound` proof refines the rank law at tight sets, bounds the reserve cost, minimizes the support of a fractional list and rounds down its coefficients. It leaves a residual row length at most $n^2$. No exact integral correction of this residual has been verified.

## Finite checks

All 1 Python diagnostics completed. 1,728 anchored binary inputs and 540 randomly generated inputs over fields with two, three and five elements. These check local determinants. The checks test particular estimates or examples. They do not establish the general theorem.

## Typesetting

The standalone source passed three pdfLaTeX passes. PDF metadata, text extraction and page renders were checked. The checksums apply to the supplied files. PDF timestamps can change on rebuilding.

[Reproduction instructions](README.md#building)
