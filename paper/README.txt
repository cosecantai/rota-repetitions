Ancillary files for the paper

    A bound for repeated decompositions into rainbow bases
    Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

Lean verifies the rational residual criterion with all subset tests. It also gives each positive-rank instance a positive integer $d$ such that every multiple of $d$ admits an exact decomposition. The proof gives no bound on $d$. The rounding argument for every sufficiently large multiplicity and the additive bound remain unverified.

FILES

    rota_repetitions.tex and rota_repetitions.pdf
        Standalone manuscript source and rendered paper.
    ../README.md and ../VERIFICATION.md
        Project layout, prerequisites, theorem scope and check record.
    ../scripts/
        Reproducibility scripts.

    ../RotaRectangular/Repetition.lean
        Rational residual criterion and exact decompositions at multiples.

HOW TO REPRODUCE

With Git and elan installed, run from the repository root

python3 scripts/verify.py


Run the finite checks with Python 3.10 or later.

python3 -B scripts/check_local_lattice.py

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_repetitions.tex || exit 1
done
