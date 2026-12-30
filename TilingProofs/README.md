# Consecutive integer squares that tile a square

**Yes, if the consecutive interval may start above 1.** This answers the arbitrary-start part of [MathOverflow 133348](https://mathoverflow.net/questions/133348/consecutive-integer-squared-square). The family proved here has at least **2^150000 + 1** members. Both board side and tile count strictly increase. Even rescaling and rearranging a fixed set of pieces could not account for that change of count.

For each member there are integers 2 ≤ a < n < W. One square of every side length a, a+1, …, n is placed at an integer origin. The closed tiles have union exactly [0,W]² and their topological interiors are pairwise disjoint. The half-open convention gives each point in [0,W)² exactly one owner. These are existence proofs at enormous sizes. The package gives formulas for the dimensions and proofs of placement without enumerating every tile.

## Where to look

- [Family result and proof](TilingFamily/FAMILY.md) explains the construction behind [Progression.distinct_real_tilings](TilingFamily/Many.lean). The starting value indexed by 0 uses the earlier construction. A quadratic progression preserves the exact sum-of-squares identity. A uniform dissection theorem [RealAudit.all_admissible](TilingFamily/FamilySquare.lean) supplies placement whenever the stated size bounds and area equation hold. Those bounds are part of the theorem.
- [Audit of the original example](TilingAudit/AUDIT.md) compares the public proof with the source question, verifies the change from a rectangle to a square and reconstructs the geometry directly on Mathlib's real plane from the integer cell counts. [RealAudit.Perfect](TilingAudit/RealAudit.lean) specifies coverage, multiplicity, interior and boundary behavior.
- [Independent checks](TilingRecheck/RECHECK.md) give a second interpretation of the original proof via an order-preserving bijection between Mathlib reals and the original cuts. They include a clean rebuild of the family and the separate kernel replay logs.

Each folder retains the contents of the corresponding source archive. Use the build instructions in its report. The original proof uses Lean 4.37.1. The additional checks and the family use Lean 4.36.0 with pinned Mathlib. The separate checks use the same dissection framework. They independently test its interpretation, proof terms and arithmetic.

## Scope and attribution

The starting example is the [Fierthraix square adaptation](https://github.com/Fierthraix/consecutive-integer-squared-square/tree/8a6af206c83360c55f4d2b24375adac543e1fa38) of [Nao Morikawa's PSR-68](https://github.com/cahlchang/perfect-sequential-rectangle-lean/releases/tag/v1.0.0). The earlier example and the new family use upstream tables and dissection methods. Source notices and licenses are retained. The family varies the dimensions inside the certified range and proves the tiling for every member.

The affirmative result conflicts with the *reported* general impossibility claim discussed by [Sgall and coauthors](https://www.sciencedirect.com/science/article/pii/S0304397525005456). It is consistent with their impossibility result for sides 1 through 24. See the [bibliographical check](TilingRecheck/HISTORY.md) for source limitations. The result makes no claim of historical priority, infinitely many examples, minimum order or simplicity in the specialized sense of square dissection.

