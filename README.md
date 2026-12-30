# A square tiled by exactly one square of each consecutive integer size

**Positive answer to [MathOverflow 133348](https://mathoverflow.net/questions/133348/consecutive-integer-squared-square).** The Lean theorem `PSR.Consecutive.square_of_consecutive_squares` proves that there exist integers $1\le a$, $a+1<n$ and $W>0$ for which the squares of side lengths
$$a+1,a+2,\ldots,n$$
tile the $W\times W$ square. Every size is used exactly once. The proof supplies one common choice of integer positions, proves the squares fit, separates every pair of interiors, and proves that the union is the entire closed square, including its boundary. The coordinate line in the final theorem is constructed from Dedekind cuts of the rationals.

[Sgall and coauthors](https://www.sciencedirect.com/science/article/pii/S0304397525005456) report a claim of nonexistence by Mullin for arbitrary starting size and give a proof of impossibility for the case 1 through 24. The construction here starts well above 1. A [2026 conference abstract](https://www.euro-online.org/conf/vocal2026/treat_abstract?paperid=59) describes exclusions for many other small cases. We have not found a prior positive construction in our search. This is a local, AI-assisted result. Priority and independent mathematical review remain open.

## What changed

The foundation is [Nao Morikawa's PSR-68 proof](https://github.com/cahlchang/perfect-sequential-rectangle-lean/releases/tag/v1.0.0) of [a particular rectangle using sizes starting at 1](https://hexagonmath.org/2612.09192v1). That work supplies the dissection tables, flexible stocks, grid arrangements, transfer argument, integer-cell geometry and real-line construction. The present proof preserves these components. Its principal changes are the number-theoretic square target, the deletion of an initial interval of sizes, redistribution of the unpaired translated region, updated area accounting and conversion of the final integer-cell statement into a square tiling.

The finite argument is independent of any proposed asymptotic theorem about larger classes of frames. Only the explicit parameters below and the compiled Lean sources enter the proof.

## Finding the interval

Choose $c=5^{180000}$ and let $d$ be the least integer strictly above $(3+\sqrt{12})c/6$ that is prime to 5. Find a root $x$ of $x^2+1=0$ modulo $c$, starting with 2 modulo 5 and repeatedly using $x\mapsto x(x^2+3)/2$ modulo increasing powers of 5. Each step can double the exponent because the new square plus one factors as $(x^2+1)^2(x^2+4)/4$.

Let $k$ be the least integer at least $3\cdot2^{999999}$ satisfying
$$k\equiv1\pmod{24d},\qquad k\equiv x\pmod c.$$
Set
$$A=\frac{c(k^2-1)}{12d},\qquad B=\frac{d(k^2+1)}c,\qquad p=\frac{B-A-k^2+1}2.$$
Both $A,B$ are even integers. Put $a=p-1$, $n=a+k^2$, $W=k(A+B)/2$. The interval has $k^2$ terms with mean $(B-A)/2$. Since $AB=(k^4-1)/12$, the usual sum of squares formula gives
$$\sum_{i=p}^{n}i^2=k^2\left(\frac{(B-A)^2}{4}+\frac{k^4-1}{12}\right)=W^2.$$

The generator is optional. The proof file `src/Numbers.lean` records $a,n,W$ as integers and directly checks
$$6 W^2 + a(a+1)(2a+1)= n(n+1)(2n+1),$$
$$1\le a<2^{1600000},\quad 2^{2000000}\le n\le 2^{2000002},\quad 2^{3000000}\le W\le2^{3000002}.$$
These three numbers have bit lengths 1,582,050, 2,000,002 and 3,000,001 respectively. The kernel reduces the arithmetic itself. No correctness hypothesis about the generator, the root computation or the choice of parameters is required.

## From equal area to an actual tiling

Every reserved size is the product of a positive label and a scale at least $2^{1600000}$. Hence deleting $1,\ldots,a$ leaves all reserved sizes untouched. The new ordinary list is precisely the complement of those reserved sizes inside $a+1,\ldots,n$.

In the small-square step let $s$ be the upper cutoff and $D$ the translation distance. Pair each eligible ordinary size in $[a+1,s]$ with its translate by $D$. Enlarge the first remaining large interval to $[s+1,D+a]$. Return the translates of the reserved sizes below $s+1$ as before. Every such size exceeds $a$, so those returns start strictly beyond $D+a$. The last large interval is unchanged. The modified partition proof checks disjointness and completeness, including both endpoints. The number and step bounds on the arithmetic progressions are preserved.

The original table verification and transfer construction therefore apply with revised bookkeeping. The shelf bounds now allow equal width and height. Exact summation uses the deleted prefix and $W^2$ as above. Finally `src/SquareResult.lean` extracts a placement from the refinement, proves exact unit-cell counts, and passes to the closed real square. The proof gives existence with an explicit choice of dimensions. It does not enumerate the coordinates of the astronomically many squares or assert minimality.

## Reproduction

Use the official Lean 4.37.1 release and Python 3.10 or newer. No Mathlib or third-party Python packages are needed for verification. From the extracted project root run

~~~sh
python verify.py --jobs 2
~~~

One worker is suitable for a smaller machine. The driver builds the 189 proof modules with warnings as errors, then runs a separate kernel replay from the standard library and checks both target dependency closures. The replay program is separate from the proof. For the proof statement, read the last theorem in `src/SquareResult.lean`. For the underlying endpoint order see `src/Continuum.lean`. The optional `witness.py` requires gmpy2 only to regenerate the three input integers.

The original PSR-68 complete archive has SHA-256 digest `231fb367ecdf189b0c70f530e11f17636fe93a32329ef1a67afe955a4c3329d9`. The source credits and change inventory accompany this package. The upstream authors have not been asked to endorse this adaptation.

## Follow-up: a certified finite family in the real plane

See [TilingProofs](TilingProofs/README.md) for an independent audit of the original construction and a new Lean theorem, [Progression.distinct_real_tilings](TilingProofs/TilingFamily/Many.lean), giving at least **2^150000 + 1** distinct board sides and tile counts. The closed-square coverage and disjoint interior statement is in Mathlib's real plane. The family is finite; it does not assert infinitely many examples, sizes beginning at 1, or minimality. Dimensions remain enormous.

The supplied [verification records](TilingProofs/TilingRecheck/RECHECK.md) include a fresh rebuild and kernel replay of 195 local modules (7,129 logical declarations), and a separate arithmetic check. The new Lean proofs use version 4.36.0; the original standalone proof remains unchanged on 4.37.1. The research is AI-assisted and no priority claim is intended. Upstream notices, licenses and the exact cited upstream archive used for the attribution audit are preserved.
