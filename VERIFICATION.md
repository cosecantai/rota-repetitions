# Verification record

24 December 2026 · Private review copy

Lean verifies the rational residual criterion with all subset tests. It also gives each positive-rank instance a positive integer $d$ such that every multiple of $d$ admits an exact decomposition. The proof gives no bound on $d$. The rounding argument for every sufficiently large multiplicity and the additive bound remain unverified.

**7 axiom checks and 9 modules replayed** with Lean 4.36.0. The allowlist contains only propext, Classical.choice and Quot.sound. Allocation and the six Packing modules come from the private packing development at `2bbdb677aeb05ddf0a846fa80dfefc2f701d690e`, with the fractional construction specialized to rational arithmetic. The proof tests every subset. The reduction to flats of tight pieces remains outside its scope.

## Finite checks

All 1 Python diagnostics completed. 1,728 anchored binary inputs and 540 randomly generated inputs over fields with two, three and five elements. These check local determinants. The checks test particular estimates or examples. They do not establish the general theorem.

## Typesetting

The standalone source passed three pdfLaTeX passes. PDF metadata, text extraction and page renders were checked. The checksums apply to the supplied files. PDF timestamps can change on rebuilding.

[Reproduction instructions](README.md#building)
