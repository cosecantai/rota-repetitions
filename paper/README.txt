Ancillary files for the paper

    A bound for repeated decompositions into rainbow bases
    Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

This manuscript has no Lean formalization. Finite computations illustrate the local integer corrections. The global rounding and multiplicity bound require independent review.

FILES

    rota_repetitions.tex and rota_repetitions.pdf
        Standalone manuscript source and rendered paper.
    ../README.md and ../VERIFICATION.md
        Project layout, prerequisites, theorem scope and check record.
    ../scripts/
        Reproducibility scripts.

HOW TO REPRODUCE


Run the finite checks with Python 3.10 or later.

python3 -B scripts/check_local_lattice.py

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_repetitions.tex || exit 1
done
