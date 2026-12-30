# Audit of a square tiled by consecutive integer sizes

Dated 30 December 2026. Local independent checks of [the candidate proof at commit 8a6af206](https://github.com/Fierthraix/consecutive-integer-squared-square/tree/8a6af206c83360c55f4d2b24375adac543e1fa38), with a separate Lean interpretation in the usual real plane. All paths below are relative to this directory. The script outputs in [checked](checked) are retained to allow comparison with a new run.

## Finding

The theorem answers **yes** to the arbitrary-start question in [Matt Watson’s MathOverflow 133348](https://mathoverflow.net/questions/133348/consecutive-integer-squared-square). There is a finite integer interval of at least two positive sizes, beginning above one, with one square per size, whose union is a single square and whose interiors are pairwise disjoint. The sizes and board side are fixed by a concrete arithmetic certificate. One common integer position per size works at every point of the board.

The construction does not claim a solution starting at one, minimality, simplicity in the technical sense of square dissections, or uniqueness of the placement. The proof establishes existence without listing the astronomical number of origins. No priority claim or endorsement by the source authors is intended. The second proof below independently checks the passage from grid cells to real squares and **shares the original dissection construction**.

## Match to the question and literature

- Watson’s [2013 question](https://mathoverflow.net/questions/133348/consecutive-integer-squared-square) explicitly allows consecutive sizes starting at an arbitrary positive integer. The posted answers and comments I examined do not supply a complete positive example. The split between the two starting conditions matters.
- [Sgall, Balogh, Békési, Dósa, Hvattum and Tuza, *Theoretical Computer Science* 1060 (2026), 115607](https://doi.org/10.1016/j.tcs.2025.115607) rule out the 70 × 70 case, including sizes 1 through 24. Their [introduction](https://www.sciencedirect.com/science/article/pii/S0304397525005456) also identifies the arbitrary-start question and attributes a general impossibility claim to Mullin for which they report no proof. I have only this secondary attribution for the older claim. The candidate contradicts that reported general claim and is compatible with the published exclusions.
- The [VOCAL 2026 abstract by Balogh and coauthors](https://www.euro-online.org/conf/vocal2026/treat_abstract?paperid=59) reports 126 candidate triples for largest size at most 1000, with more than 100 ruled out. The present witness lies far outside that range.
- [Sinity’s disjoint-rectangles theorem](https://hexagonmath.org/2612.05604v1) distributes the squares across multiple rectangles. [Nao Morikawa’s PSR-68](https://hexagonmath.org/2612.09192v1) gives one rectangle for sizes 1 through n with n = 3m² and m = 2^1,000,000. Its sides m(n+1) and m(2n+1)/2 differ by m/2. Making the target square while dropping a prefix is a substantive extra step. These sources were checked for overlap. A targeted literature search cannot establish historical priority.

## Statement and proof audit

In [source/src/SquareResult.lean](source/src/SquareResult.lean), the theorem `PSR.Consecutive.square_of_consecutive_squares` uses a **cutoff** a. The first included side is a+1. In [RealSquare.lean](RealSquare.lean), the theorem `RealAudit.consecutive_real_squares` calls that **first side** a. The following checks address possible ways an apparent tiling could fail.

| Concern | What enforces it |
| --- | --- |
| Empty or singleton interval, zero tiles or a single full-board tile | The source proves 1 ≤ cutoff and cutoff + 1 < n. The second theorem also proves n < W. |
| Missing or repeated lengths | `mem_window` and `window_distinct` in [Target](source/src/Target.lean) specify exactly cutoff+1 through n, without duplicates. The refinement supplies a permutation of these extents. `coordinates` recovers a function of size respecting that permutation. The second theorem also gives the exact finite cardinality, injectivity of the tile map on the interval, and nonempty interiors. |
| Different placements at different points | Origins are chosen before universal quantification over points. Both coordinates are integers. The same map is used for all geometric obligations. |
| Mere area equality | [VerifiedTables](source/src/VerifiedTables.lean) and [ShelfTransfer](source/src/ShelfTransfer.lean) supply the assembly. Running the refinement on a filled frame proves equality of cell counts **at every integer pair**, including pairs outside the frame. A square contributes 0 or 1 at each pair. |
| Overlaps, exterior spill, internal holes | [RealAudit.lean](RealAudit.lean) proves that a hit forces a unique label via the length of the filtered list. The first and last cells of each positive tile imply containment. If two open interiors intersect, taking the coordinatewise maximum of their lower corners gives a common occupied cell, impossible for distinct labels. |
| Boundary omitted | In the second proof a real coordinate strictly below W belongs to the closed unit cell starting at its floor. At W use the cell starting at W−1. This handles all four edges and corners. Equality of unions holds for closed squares. A separate unique-ownership proof uses left-closed, right-open intervals on both coordinates of [0,W)². Shared edges of closed squares are allowed. |
| Artificial coordinate space | [Continuum](source/src/Continuum.lean) uses inhabited, proper, downward closed rational cuts without a greatest member. Order is inclusion, strict order is failure of reverse inclusion, and an integer endpoint is its strict rational lower set. It proves totality and correct endpoint order. The separate proof uses Mathlib ℝ × ℝ, ordinary interval sets and actual topological interiors, bypassing this choice of model. |

### Adaptation and certificate

[provenance.py](provenance.py) directly compared the 190 submitted Lean files to the [PSR-68 complete release](https://github.com/cahlchang/perfect-sequential-rectangle-lean/releases/tag/v1.0.0). There are 169 byte-for-byte matches including the replay driver, 19 changed modules and two added files. The inventory agrees with [source/NOTICE](source/NOTICE). See also the [original credits](source/PSR-LICENSE.md) and [upstream notice](source/UPSTREAM-NOTICE), including Stuart Anderson’s dissection catalogue and Sinity’s data.

The omitted prefix ends strictly below 2^1,600,000. Each reserved size is a positive multiple of a scale at least that large. [Distinct](source/src/Distinct.lean) partitions the new window into those reserves and their complement. In [BandSeries](source/src/BandSeries.lean) and [BandSeriesAssemble](source/src/BandSeriesAssemble.lean) the ordinary short range begins at a+1. Its translates by D begin at D+a+1. The unpaired left interval now extends through D+a. Reserved originals in the short range also exceed a, so their translated returns lie beyond D+a. The partition proof handles the two endpoints and prevents loss or duplication. [Surface](source/src/Surface.lean) restores the missing prefix only for the area calculation, then cancels it. The shelf estimates use the new bounds and equal dimensions.

[dimensions.py](dimensions.py) verifies all 200 entries in the source manifest. It parses the three hexadecimal expression trees in [Numbers](source/src/Numbers.lean) independently by bit shifts, without executing the generator. For cutoff a, last side n, board side W and m = n−a it checks

    12 W² = m [3(n+a+1)² + m² − 1].

This is the second moment about the mean of consecutive sizes. It also recovers the integral parameter k with k² = m, the two even factors A,B, and the congruences and least representatives behind the witness. The respective bit lengths of a, n, W and m are 1,582,050, 2,000,002, 3,000,001 and 2,000,002. The generator has no role in verification. Lean’s opaque witness itself contains proofs by kernel reduction of the arithmetic identity and inequalities.

## Checks and their scope

- The original build uses Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. The clean run built 189 modules with warnings as errors, then replayed 7,172 logical declarations using the [supplied driver](source/src/ReplayProof.lean) from a standard-library environment. The driver separately identifies 62 compiler-generated helpers outside the logical count, of which 61 are partial recursion helpers and one is a constructor-index implementation. The transitive checks reject unsafe or partial dependencies, unapproved axioms and unresolved names. Placement uses 5,482 local declarations in 187 modules. The final theorem uses 5,524 in 188 modules. Only propext, Classical.choice and Quot.sound occur in either closure. The [fresh replay](checked/replay.txt) ends with `ReplayOK files=189 goals=2` and matches the recorded release log byte for byte. The source tree at the start and end of this run had Git object ID `669f7aa1b20badac11cdbeb35a42e9d715934b45`.
- The separate real-plane check uses Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and [Mathlib fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The available pinned Mathlib build used this Lean version. The port prepends `import Compat436` only to `Residues.lean` and `BandProductFactors.lean`. [Compat436.lean](Compat436.lean) defines Euclidean recursion and proves the older library’s missing Bézout interface in Lean. It introduces no axiom.
- [RealSquare.lean](RealSquare.lean) starts from `Fixed.assemble Rim.allShelves`, runs its refinement and transfers coverage across a permutation. It imports neither `SquareResult` nor `Continuum`. The separately written theorem `RealAudit.realize` supplies the real-plane reasoning. The 190 compatibility-build modules, then both new proof files, compiled with warnings as errors. The [new final statement](checked/RealSquare.log), intermediate placement and geometric theorem all report only propext, Classical.choice and Quot.sound. This is an additional Lean compile and axiom check. The separate full replay applies to the original 4.37.1 proof.

## Reproduction

Use a POSIX shell, Python 3.10+ without optimization, and official Lean toolchains. The package includes both source archives, the new proof files, logs and scripts. It does not bundle compiler binaries or Mathlib. Preserve line endings by extracting the ZIP directly. All commands below start in the extracted TilingAudit folder.

```sh
sha256sum -c AUDIT-SHA256SUMS
python3 dimensions.py source
python3 provenance.py source PSR-68-complete.zip
# With lean 4.37.1 on PATH
bash fresh.sh "$PWD/source"
```

For the additional real-plane check, use an already built Mathlib checkout at the pinned commit and Lean 4.36.0 on PATH. Obtain the package search path from its Lake environment. The following shell snippet makes any relative entries absolute before leaving that directory.

```sh
mathlib=/absolute/path/to/mathlib4
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
MATHLIB_LEAN_PATH=$(cd "$mathlib" && lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')
export MATHLIB_LEAN_PATH
bash mathlib.sh source
```

Each build writes to its own new directory and rejects existing output to avoid stale objects. For a repeat run unpack a fresh directory. The new checker and proof files are supplied under the [Apache License 2.0](source/LICENSE). The original notices and attribution are preserved in the source snapshot and the PSR-68 archive.
