# Many consecutive-integer squared squares

30 December 2026. A local extension of the audited [consecutive-integer square construction](https://github.com/Fierthraix/consecutive-integer-squared-square/tree/8a6af206c83360c55f4d2b24375adac543e1fa38) based on [Morikawa’s PSR-68](https://hexagonmath.org/2612.09192v1). The original source and notices are retained in [source](source). No claim of priority, optimality or independent review is made. This extension concerns the arbitrary-start part of [MathOverflow 133348](https://mathoverflow.net/questions/133348/consecutive-integer-squared-square).

## Result

[Many.lean](Many.lean) states `Progression.distinct_real_tilings`. There are **at least 2^150000 + 1** consecutive-integer tilings with strictly increasing board sides and strictly increasing numbers of tiles. This lower bound is finite. Each tiling uses one square per integer in its inclusive interval [a,n] with 2 ≤ a < n < W. The origins are integer pairs and the board is [0,W]² in Mathlib’s real plane. The closed union, disjoint topological interiors, injectivity, nonempty interiors and unique ownership of half-open points are specified in [RealAudit.Perfect](RealAudit.lean).

[FamilySquare.lean](FamilySquare.lean) also gives a uniform theorem `RealAudit.all_admissible`. Here the parameter a is the **omitted cutoff**, so that the first tile has size a+1. For every triple of natural numbers a,n,W satisfying the following bounds and equation there is such a tiling.

    1 ≤ a < 2^1600000
    2^2000000 ≤ n ≤ 2^2000002
    2^3000000 ≤ W ≤ 2^3000002
    6 W² + a(a+1)(2a+1) = n(n+1)(2n+1).

The hypotheses on scale are essential to this proof. Area equality alone does not suffice in general. The independent audit of the earlier fixed example remains a separate artifact.

## How the proof varies the dimensions

[family.py](family.py) copies the submitted modules into an isolated build. It replaces the single opaque arithmetic witness by an arbitrary instance of the existing dimensions record. In dependent modules the instance becomes a section parameter. Three explicit applications receive the new parameter. One style check for unused section variables is disabled. The Lean 4.36 compatibility import is used in two files, as in the audit. The fresh uniform theorem itself takes the inequalities and area identity as explicit hypotheses, without a hidden typeclass assumption.

The table statements acquire instance arguments through intervening proofs. To keep the numerical tests closed, [mirror.py](mirror.py) extracts the first coordinates of the existing table entries into plain literal lists. Lean proves by reflexivity that every such list equals the appropriate projection of the original table. Rewriting by those equalities restores closed computations for kernel reduction of the sortedness, amount bounds and coprimality tests. The script cannot justify a mismatched list. No dissection entry is assumed valid, and the original kernel computations checking the input rows are retained.

## Arithmetic progression

Write the concrete seed as (a,k,H,P,e,f). The six natural numbers are reconstructed in [seed.py](seed.py) from the audited interval and verified by kernel reduction in the generated Initial.lean against [Seed.lean](Seed.lean). The recovery uses k² equal to the original tile count, H equal to the original board side divided by k, and the positive integers c,d in the [witness construction](source/README.md). Set P = 24cd, e = 12d² − c² − 12cd and f = c² + 12d². The generator only provides data. Lean checks every required property of the seed.

For integer t from 0 through 2^150000, define

    q = t(2k + Pt)
    K = k + Pt
    A = a + e·q
    B = H + f·q
    N = A + K²
    W = KB.

The intended tile sizes are A+1 through N. The seed satisfies three coefficient identities.

    12H² + 1 = 3(2a + k² + 1)² + k⁴
    24Hf = 6(2a + k² + 1)(2e + P) + 2k²P
    12f² = 3(2e + P)² + P².

Since K² = k² + Pq, multiplying by 1, q and q² respectively and adding yields 12B² + 1 = 3(2A + K² + 1)² + K⁴. This is exactly the area equation for the new interval after multiplication by K² and cancellation. [SeedCalc.lean](SeedCalc.lean) proves the identity symbolically. The bounds in [SeedBounds.lean](SeedBounds.lean) use Pt ≤ 2^992000, q ≤ 2^1150003, e ≤ 2^430000 and f ≤ 2^845000, together with the certified starting bounds. This keeps every triple inside the required range.

P is positive, so K and the number K² of tiles increase strictly with t. B is positive and nondecreasing, so W = KB increases strictly too. The final statement uses the finite index type Fin (2^150000 + 1) and the actual cardinality of the interval of tile sizes.

## Verification

The check uses Lean 4.36.0 and [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). All 190 modules in the generalized construction compiled with warnings as errors. The new numerical seed has no axiom dependencies. The [uniform theorem](checked/checkedFamilySquare.log) and the [unconditional family theorem](checked/checkedMany.log) report only propext, Classical.choice and Quot.sound. The first successful build was incremental. The clean-build script starts from empty output directories and checks that all generated sources agree byte for byte with the recorded hashes. This extension has been typechecked and axiom-audited. The earlier 189-file standalone kernel replay in TilingAudit.zip pertains to the fixed original example.

For a clean run extract the archive, enter its top-level directory and use a POSIX shell with Python 3.10+ and Lean 4.36.0 on PATH. A matching, already built Mathlib checkout is needed. No compiled objects are bundled.

```sh
sha256sum -c FAMILY-SHA256SUMS
mathlib=/absolute/path/to/mathlib4
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
MATHLIB_LEAN_PATH=$(cd "$mathlib" && lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')
export MATHLIB_LEAN_PATH
bash family.sh source
```

The scripts generate modified modules under family/ and a separate numerical certificate Initial.lean. They leave source/ untouched. The [original notice](source/NOTICE), [licensing and data credits](source/PSR-LICENSE.md) and [upstream notice](source/UPSTREAM-NOTICE) accompany this work. New proof and checker files are supplied under the [Apache License 2.0](source/LICENSE).
