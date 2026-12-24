# A bound for repeated decompositions into rainbow bases

**Sidhartha Mani and Pranjal Mittal** · Coresource AI, Inc.

[Paper](paper/rota_repetitions.pdf) · [TeX source](paper/rota_repetitions.tex)

How many copies of each occurrence suffice to make a decomposition possible? The Lean proof gives exact decompositions for **every integer $k\ge C n^{3/2}(\log(2n))^{5/2}$** for a universal $C>0$. For any number $N$ of output columns, Lean also gives logarithmic additive error and a simultaneous exponential-moment bound.

## How the construction works

For the two rows $(a,b)$ and $(a,b)$ with independent $a,b$, use $(a,b)$ and $(b,a)$ as columns. Repeating this decomposition $k$ times uses all $4k$ copies exactly once. The general argument reserves corrections before rounding, without assuming a one-copy solution.

## Related work

[Lin, Theorem 1.2](https://hexagonmath.org/pdf/2612.01759v1) gives the sufficient threshold $2n^5$ for arbitrary matroids. Theorem 1 improves its asymptotic order. The constant in Section 12 is large, so the comparison depends on the rank.

For vector spaces, [Hernandez Juan, Theorem 1.3](https://hexagonmath.org/pdf/2611.00941v1) proves eventual decomposability for each input. [Ercan](https://arxiv.org/abs/2612.11180) gives the smaller threshold $\lceil n/2\rceil$ in characteristic zero. The results here apply to arbitrary matroids.

## Theorem 1

[Repetition.matroidMain](RotaRepetitions/MainTheorem.lean) chooses a single constant before the rank, matroid and bases. Here is the statement inside the Repetition namespace.

~~~lean
theorem matroidMain :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} (n : ℕ) (M : Matroid α) (lab : Fin n × Fin n → α),
    0 < n → M.eRank = n → (∀ i, M.IsBase (Set.range fun j => lab (i,j))) →
    ∀ k : ℕ, C * (n:ℝ)^(3/2:ℝ) * log (2*(n:ℝ))^(5/2:ℝ) ≤ k →
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn lab ↑U ∧ M.IsBase (lab '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k
~~~

The labels identify the ground elements of the matroid. Each slot in the input has its own index even if two slots carry the same label. The output counts $c(U)$ give $kn$ bases, use one occurrence per row, preserve distinct labels inside each column and use each slot exactly $k$ times.

[Repetition.matroidRepetitionBound](RotaRepetitions/RepetitionBound.lean) gives the more precise sufficient threshold $9P+2AnL$, where $L=1+\lceil\log_2 n\rceil$, $A=64+\lceil10\exp(32)\rceil$, $H=1+\lceil3920\sqrt n L^{3/2}\rceil$ and $P=72000nLH$. The constant is large, so the alternative bounds below may be more useful in particular ranks.

1. [Bank](RotaRepetitions/Bank.lean) holds back trades that can repair the final errors. [Improve](RotaRepetitions/Improve.lean) fills the reserve to a logarithmic tolerance.
2. [Prescribe](RotaRepetitions/Prescribe.lean) forces one selected entry into a column. [Drive](RotaRepetitions/Drive.lean) and [Support](RotaRepetitions/Support.lean) control a linear score and the Euclidean size of the column at once.
3. [Hull](RotaRepetitions/Hull.lean) turns the score estimate into a rational approximation. [Near](RotaRepetitions/Near.lean) rounds the columns, preserving their number exactly.
4. [RepetitionBound](RotaRepetitions/RepetitionBound.lean) absorbs all remaining errors and returns to the original matroid. [MainTheorem](RotaRepetitions/MainTheorem.lean) converts the explicit threshold to the real-exponent statement.

## Quartic bound

[Repetition.matroidQuarticBound](RotaRepetitions/Quartic.lean) proves Theorem 3. The inputs are $n$ indexed bases of an arbitrary rank-$n$ matroid. The output consists of $kn$ rainbow bases using every indexed occurrence exactly $k$ times. In particular no divisibility condition is needed. For $n>540$ the verified threshold is below Lin's $2n^5$.

1. [Reserve](RotaRepetitions/Reserve.lean) refines the rank function at tight sets. On this refinement any reserve of $m$ rainbow bases admits a fractional completion if $k\ge nm$.
2. [Short trades](RotaRepetitions/ShortTrades.lean), [triangles](RotaRepetitions/Triangle.lean) and [assignments](RotaRepetitions/Assign.lean) give $2n^2$ instructions. Each instruction exchanges two lists of at most 54 rainbow bases.
3. [Sparse rounding](RotaRepetitions/Discrepancy.lean) preserves the list length and leaves at most $4n$ error per instruction. [Transport](RotaRepetitions/Transport.lean) rounds the matrix of slot assignments within $n$ per cell, retaining both margins.
4. [Features](RotaRepetitions/Features.lean) combines the two integer lists of instruction counts. Holding $5n$ copies of both sides of each trade covers the signed difference. The reserve has at most $1080n^3$ columns.

~~~lean
theorem matroidQuarticBound {α : Type*} (M : Matroid α) (π : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => π (i,j)))
    (k : ℕ) (large : 1080*n^4 ≤ k) :
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn π ↑U ∧ M.IsBase (π '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k
~~~

## Sharper threshold from feature rounding

[Repetition.matroidFeatureBound](RotaRepetitions/FeatureRound.lean) verifies a second sufficient threshold of $864n^2(1+\lceil 49\sqrt{2nL}\rceil)$, where $L=1+\lceil\log_2 n\rceil$. Each column uses at most $2n$ binary instructions. Grouped rounding controls all of their counts in one draw. A capacity-one transportation argument corrects the slot margins with at most one further unit of error. [Spare.lean](RotaRepetitions/Spare.lean) constructs the reference by symmetric exchanges. The reserve then costs at most four units of multiplicity per column.

~~~lean
theorem matroidFeatureBound {α : Type*} (M : Matroid α) (lab : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => lab (i,j)))
    (k : ℕ) (large : 864*n^2*(Walk.margin n + 1) ≤ k) :
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn lab ↑U ∧ M.IsBase (lab '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k
~~~

## A quadratic bound up to logarithms

[FramePrice.lean](RotaRepetitions/FramePrice.lean) constructs the common affine price in Section 3 for the original rows. [GapPrice.lean](RotaRepetitions/GapPrice.lean) proves the row adjustment in Section 5 using infima of rational allocation costs. It also bounds the cost of the designated reference with a decomposable complement. [Atlas.lean](RotaRepetitions/Atlas.lean) gives the weighted local trade with at most 27 columns per side. [DirectMenu.lean](RotaRepetitions/DirectMenu.lean) chooses all direct trades simultaneously. Each pair of lists has at most 108 bases per side and every point or normalized subset test costs at most $68000 nL$ across the family. [Corrections.lean](RotaRepetitions/Corrections.lean) proves the final-row correction identity, including the spanning forest and the dyadic bounds. [Bank.lean](RotaRepetitions/Bank.lean) turns these adjustments into a fixed reserve at cost $72000 nLH$. [Repetition.matroidQuadraticLogBound](RotaRepetitions/Assembly.lean) proves Theorem 5 by rounding on the entire polytope with $H=98 nL$. [Improve.lean](RotaRepetitions/Improve.lean) verifies the fill procedure with an explicit tolerance. The smaller-hull argument and its final use are verified in the files listed above for Theorem 1.

~~~lean
theorem matroidQuadraticLogBound {α : Type*} (M : Matroid α) (lab : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => lab (i,j)))
    (k : ℕ) (large : 7056000*n^2*(depth n)^2 ≤ k) :
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn lab ↑U ∧ M.IsBase (lab '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k
~~~

## Additive estimate

[Repetition.matroidAdditiveLaw](RotaRepetitions/Unbiased.lean) gives a finite probability distribution on lists of any length $N$. It preserves every occurrence count in expectation and bounds the absolute error by $2n$ on every outcome. The stronger [Repetition.Walk.matroidConcentration](RotaRepetitions/Concentration.lean) proves Theorem 2. It controls all linear tests of the same joint law and gives a single list whose counts are all close to $N/n$.

~~~lean
theorem matroidConcentration {α : Type*} (M : Matroid α) (lab : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => lab (i,j))) (N : ℕ) :
    ∃ a : Sample (Fin N → Finset (Fin n × Fin n)),
      (∀ ω i, let U := a.val ω i
              (∀ j, (row j ∩ U).card = 1) ∧ Set.InjOn lab ↑U ∧
                M.IsBase (lab '' (U : Set (Fin n × Fin n)))) ∧
      (∀ e, a.avg (fun x => (countAt x e : ℝ)) = (N : ℝ)/n) ∧
      (∀ z : Fin n × Fin n → ℝ,
        a.avg (fun x => exp (∑ e, ((countAt x e : ℝ) - (N : ℝ)/n) * z e))
          ≤ exp (360 * levels n * ∑ e, (z e)^2)) ∧
      ∃ ω, ∀ e, |(countAt (a.val ω) e : ℝ) - (N : ℝ)/n| ≤ 363 * levels n
~~~

## Subgaussian rounding

[Repetition.Walk.signing](RotaRepetitions/Signing.lean) proves the signing estimate used in Sections 8 and 10. For any finite family of unit-ball vectors it produces a single finite law on unbiased signs. At every test vector $z$ the exponential moment is at most $\exp(20\|z\|^2)$. This formalizes the Gram–Schmidt walk estimate of [Bansal, Dadush, Garg and Lovett](https://arxiv.org/abs/1708.01079) by a two-point potential. For uniform groups, [Groups.lean](RotaRepetitions/Groups.lean) splits each group as evenly as possible, preserving the marginals. [Choice.lean](RotaRepetitions/Choice.lean) scales future rows. [Stages.lean](RotaRepetitions/Stages.lean) composes the conditional laws over contractions and sums the resulting harmonic costs.

## Separate factorial argument

The public theorem [Repetition.matroidFactorialBound](RotaRepetitions/Walk.lean) covers every integer $k\ge(n-1)n!$. It permits arbitrary overlapping input bases and counts each occurrence separately. This elementary bound is asymptotically weaker than Lin's published bound.

1. [Walk.lean](RotaRepetitions/Walk.lean) counts all $n!$ paths through the exchange matchings. Each occurrence appears $(n-1)!$ times.
2. [Trades.lean](RotaRepetitions/Trades.lean) replaces $n(n-1)$ copies of a reference rainbow basis with $n^2$ rainbow bases. This adds one copy of each occurrence.
3. For any feasible $d>0$, write $k=qd+t$ with $0\le t<d$. When $q\ge n(n-1)$, take $q$ copies of a $d$-decomposition. Apply the replacement to each of $t$ chosen columns of the original list and its copies. This proves every $k\ge n(n-1)d$ feasible. Substitute $d=(n-1)!$.

[Repetition.lean](RotaRepetitions/Repetition.lean) gives the separate rational residual criterion and the earlier denominator argument.

## Status

Lean verifies all five numbered theorems in every positive rank, including arbitrary overlap of the input bases. Theorem 1 gives exact decompositions for every integer $k\ge C n^{3/2}(\log(2n))^{5/2}$ with a universal $C>0$. Theorem 2 covers every requested length $N$ with mean $N/n$ at every occurrence, joint exponential moments bounded by $\exp(360L\|z\|^2)$ and an outcome with errors at most $363L$, where $L=1+\lceil\log_2 n\rceil$. Theorems 3, 4 and 5 give alternative sufficient thresholds $1080n^4$, $864n^2(1+\lceil49\sqrt{2nL}\rceil)$ and $7\,056\,000n^2L^2$, respectively. The factorial bound is verified separately. The $k=1$ conjecture remains open.

The manuscript and Lean proof are ready for independent review. The proof of Theorem 1 uses the explicit construction in Section 12. The analytic presentation in Sections 3–9 uses different intermediate estimates. A clean build with Lean 4.36.0 passed 337 axiom checks and kernel replay of all 74 local modules. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Layout

The [paper directory](paper/) contains the standalone source, PDF and [ancillary guide](paper/README.txt). The [scripts directory](scripts/) contains the reproducibility tools.

[RotaRepetitions.lean](RotaRepetitions.lean) imports the library. [Audit.lean](Audit.lean) checks the statements and reports their axioms. [Replay.lean](scripts/Replay.lean) replays the modules in dependency order.

## Building

Install elan and Git, then run these commands from the repository root.

~~~sh
lake exe cache get
python3 scripts/verify.py
~~~

The optional local lattice checks cover 1,728 binary inputs and 540 random examples. Run them with Python 3.10 or later.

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

The [Apache License 2.0](LICENSE) covers the Lean code and Python checks.
The authors retain rights to the manuscript and PDF. [CC BY 4.0](paper/LICENSE) is proposed for the paper, subject to author approval.
