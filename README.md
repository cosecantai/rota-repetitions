# A bound for repeated decompositions into rainbow bases

**Sidhartha Mani and Pranjal Mittal** · Coresource AI, Inc. · Private review draft

[Paper](paper/rota_repetitions.pdf) · [TeX source](paper/rota_repetitions.tex) · [Verification](VERIFICATION.md) · [Review notes](REVIEW.md)

How many copies of each occurrence suffice to make a decomposition possible? We propose a bound of $C n^{3/2}(\log(2n))^{5/2}$ for arbitrary rank-$n$ matroids. The conclusion applies to every integer multiplicity above that threshold.

## How the construction works

For the two rows $(a,b)$ and $(a,b)$ with independent $a,b$, use $(a,b)$ and $(b,a)$ as columns. Repeating this decomposition $k$ times uses all $4k$ copies exactly once. The general argument reserves corrections before rounding, without assuming a one-copy solution.

## Related work

Lin gives the sufficient bound $2n^5$. We follow the integral correction strategy and bound the required multiplicity through local exchanges, sampling and discrepancy. See [Lin, The lattice of rainbow bases in a matroid and a polynomial bound for repeated decompositions](https://hexagonmath.org/pdf/2612.01759v1). [Literature notes](NOVELTY.md) record the limits of the comparison.


## Formal proof

The public theorem [Repetition.matroidFactorialBound](RotaRectangular/Walk.lean) covers every integer $k\ge(n-1)n!$. It permits arbitrary overlapping input bases and counts each occurrence separately. This elementary bound is asymptotically weaker than Lin's published bound.

1. [Walk.lean](RotaRectangular/Walk.lean) counts all $n!$ paths through the exchange matchings. Each occurrence appears $(n-1)!$ times.
2. [Trades.lean](RotaRectangular/Trades.lean) replaces $n(n-1)$ copies of a reference rainbow basis with $n^2$ rainbow bases. This adds one copy of each occurrence.
3. For any feasible $d>0$, write $k=qd+t$ with $0\le t<d$. When $q\ge n(n-1)$, take $q$ copies of a $d$-decomposition. Apply the replacement to each of $t$ chosen columns of the original list and its copies. This proves every $k\ge n(n-1)d$ feasible. Substitute $d=(n-1)!$.

[Repetition.lean](RotaRectangular/Repetition.lean) gives the separate rational residual criterion and the earlier denominator argument.

## Progress toward a polynomial threshold

[Reserve.lean](RotaRectangular/Reserve.lean) proves a separate partial decomposition bound. The theorem `Repetition.reserveAndRound` first refines the rank function while preserving the input bases. Each rainbow basis for this refinement remains valid in the original matroid. For any reserve of $m$ such bases and $k\ge nm$, it constructs additional integral columns leaving at most $n^2$ unused occurrences per row. The residual counts satisfy every scaled rank inequality and all residual row sums agree.

The remaining step for this approach is an integral correction procedure using the reserved bases. The factorial bound above does not use this partial decomposition.

## Status

Lean verifies exact decomposition for every integer $k\ge (n-1)n!$ in every positive rank, including overlapping input bases. It also verifies the rational residual criterion with all subset tests. The proposed polynomial threshold and the additive bound remain unverified. The unrestricted conjecture remains open in this work.

The manuscript has been typeset and the included checks have run. Independent review is pending. Track the supply of integer corrections through the final rounding step and check every multiplicity above the threshold.

## Layout

The [paper directory](paper/) contains the standalone source, PDF and [ancillary guide](paper/README.txt). The [scripts directory](scripts/) contains the reproducibility tools. The [checksums](SHA256SUMS) identify the files in this review package.

## Building

Install elan and Git and run `python3 scripts/verify.py` at the root to build the library, audit dependencies and replay every local module.


Run the finite checks with Python 3.10 or later.

~~~sh
python3 -B scripts/check_local_lattice.py
~~~

In the paper directory run pdfLaTeX three times to resolve the references. The TeX source contains its own bibliography.

~~~sh
cd paper
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode rota_repetitions.tex || exit 1
done
~~~

## License

The [Apache License 2.0](LICENSE) covers the code. The authors retain the rights to the manuscript and PDF. Redistribution of the draft awaits approval.
