import VerifiedTables
import ShelfTransfer
import RealAudit

/- This proof starts from the dissection refinement and supplies its own
independent interpretation in the standard Mathlib real plane. No imports
of the original SquareResult or Continuum files are required. -/
namespace RealAudit
open PSR PSR.Example Set

set_option linter.concreteInstances false in
theorem witness_perfect [dim : Dimensions] : ∃ p : ℕ → ℤ × ℤ, Perfect (Example.skip+1) n w p := by
  have h : Refines [(w,w)] ((window n).map sq) := Fixed.assemble Rim.allShelves
  obtain ⟨rects,extent_labels,covered⟩ := h.run (fills_box _)
  obtain ⟨p,perm⟩ := coordinates (window_distinct n) extent_labels
  have cov : exact (frame w w) ((window n).map fun k => square (p k) k) := by
    intro i j
    rw [← sumAt_perm _ perm]
    exact covered i j
  exact ⟨p,realize (by omega) nondegenerate.2.1
    (fun k => by rw [mem_window,mem_Icc]; omega) cov⟩


set_option exponentiation.threshold 3000002
/-- The grid argument is uniform in the area equation and numerical bounds. -/
theorem family_dimensions (d : Dimensions) :
    2 ≤ d.cutoff + 1 ∧ d.cutoff + 1 < d.last ∧ d.last < d.side ∧
    ∃ p, Perfect (d.cutoff+1) d.last d.side p := by
  have hw : d.last < d.side :=
    lt_of_le_of_lt d.small
      (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
        (by decide : 2000002 < (3000000:ℕ))) d.lower)
  exact ⟨Nat.succ_le_succ d.positive, @skip_small d, hw, @witness_perfect d⟩

theorem all_admissible (a n W : ℕ)
    (ha : 1 ≤ a) (ha' : a < 2^1600000)
    (hn : 2^2000000 ≤ n) (hn' : n ≤ 2^2000002)
    (hW : 2^3000000 ≤ W) (hW' : W ≤ 2^3000002)
    (area : 6 * (W * W) + a*(a+1)*(2*a+1) = n*(n+1)*(2*n+1)) :
    2 ≤ a+1 ∧ a+1 < n ∧ n < W ∧ ∃ p, Perfect (a+1) n W p :=
  family_dimensions ⟨a,n,W,ha,ha',hn,hn',hW,hW',area⟩

#print axioms all_admissible
#check all_admissible
end RealAudit
