Ancillary files for the paper

    A bound for repeated decompositions into rainbow bases
    Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

Lean verifies all five theorems, including overlapping input bases.
The main result applies to every integer above the threshold in Theorem 1.
The case of one copy remains open. Section 12 describes the formal proof.

FILES

    rota_repetitions.tex and rota_repetitions.pdf
        Standalone manuscript source and rendered paper.
    ../README.md
        Project layout, prerequisites, theorem scope and check record.
    ../scripts/
        Reproducibility scripts.

    ../RotaRepetitions/MainTheorem.lean and RepetitionBound.lean
        Theorem 1 in matroidMain, including the universal constant and real exponents.
        matroidRepetitionBound gives the version with explicit ceilings from Section 12.
    ../RotaRepetitions/Improve.lean, Support.lean, Smaller.lean and Near.lean
        Filling, deterministic sampling, rational approximation and final rounding.

    ../RotaRepetitions/Repetition.lean
        Rational residual criterion and exact decompositions at multiples.

    ../RotaRepetitions/Trades.lean
        Pair exchanges and removal of the divisibility condition.
    ../RotaRepetitions/Walk.lean
        Factorial-period walk and uniform eventual threshold.

    ../RotaRepetitions/Reserve.lean
        Tight-set refinement, reserve cost and sparse partial rounding.

    ../RotaRepetitions/Assembly.lean, Bank.lean, Completion.lean, Signal.lean and VectorRound.lean
        Theorem 5, including the final matroid statement matroidQuadraticLogBound.
    ../RotaRepetitions/Corrections.lean, DirectMenu.lean, Forest.lean and Route.lean
        Simultaneous direct corrections, final-row correction and dyadic interval control.
    ../RotaRepetitions/Spare.lean and FeatureRound.lean
        Theorem 4, including the final matroid statement matroidFeatureBound.
    ../RotaRepetitions/Quartic.lean
        Theorem 3, including the final matroid statement matroidQuarticBound.
    ../RotaRepetitions/Features.lean, Discrepancy.lean and Transport.lean
        Exact-length rounding, integer transport and bounded corrections.
    ../RotaRepetitions/Reach.lean, ShortTrades.lean, Triangle.lean and Assign.lean
        Exchange arguments and two families of instructions.
    ../RotaRepetitions/Stock.lean
        Counts, usage and the separate quintic threshold.

    ../RotaRepetitions/Unbiased.lean
        Finite distribution with exact means and a linear additive bound.

    ../RotaRepetitions/Signing.lean
        Subgaussian signing estimate for the Gram–Schmidt walk.

    ../RotaRepetitions/Concentration.lean
        Theorem 2, including the simultaneous moment and logarithmic bounds.

HOW TO REPRODUCE

With Git and elan installed, run from the repository root

lake exe cache get
python3 scripts/verify.py


Run the finite checks with Python 3.10 or later.

python3 -B scripts/check_local_lattice.py

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_repetitions.tex || exit 1
done

LICENSE

    Apache License 2.0 for code and checks. See ../LICENSE.
    The authors retain rights to the manuscript and PDF.
    The proposed CC BY 4.0 license awaits author approval.
