import VerifiedTables
import ShelfTransfer
import RealAudit

/- This proof starts from the dissection refinement and supplies its own
independent interpretation in the standard Mathlib real plane. No imports
of the original SquareResult or Continuum files are required. -/
namespace RealAudit
open PSR PSR.Example Set

theorem witness_perfect : ∃ p : ℕ → ℤ × ℤ, Perfect (Example.skip+1) n w p := by
  have h : Refines [(w,w)] ((window n).map sq) := Fixed.assemble Rim.allShelves
  obtain ⟨rects,extent_labels,covered⟩ := h.run (fills_box _)
  obtain ⟨p,perm⟩ := coordinates (window_distinct n) extent_labels
  have cov : exact (frame w w) ((window n).map fun k => square (p k) k) := by
    intro i j
    rw [← sumAt_perm _ perm]
    exact covered i j
  exact ⟨p,realize (by omega) nondegenerate.2.1
    (fun k => by rw [mem_window,mem_Icc]; omega) cov⟩

set_option exponentiation.threshold 3000002 in
/-- One integer origin per size. Every size is strictly less than the board side.
The actual interiors are those of Mathlib's product of its usual real line. -/
theorem consecutive_real_squares :
    ∃ a n W : ℕ, 2 ≤ a ∧ a < n ∧ n < W ∧
      (Finset.Icc a n).card = n+1-a ∧
      ∃ p : ℕ → ℤ × ℤ,
        (⋃ k ∈ Icc a n,
          Icc ((p k).1 : ℝ) ((p k).1 + (k:ℝ)) ×ˢ Icc ((p k).2 : ℝ) ((p k).2 + (k:ℝ)))
          = Icc 0 (W:ℝ) ×ˢ Icc 0 (W:ℝ) ∧
        (Icc a n).PairwiseDisjoint (fun k => interior
          (Icc ((p k).1 : ℝ) ((p k).1 + (k:ℝ)) ×ˢ Icc ((p k).2 : ℝ) ((p k).2 + (k:ℝ)))) ∧
        InjOn (tile p) (Icc a n) ∧
        (∀ k ∈ Icc a n, (interior (tile p k)).Nonempty) ∧
        ∀ pt ∈ Ico 0 (W:ℝ) ×ˢ Ico 0 (W:ℝ),
          ∃! k, k ∈ Icc a n ∧ pt ∈ halfTile p k := by
  have h : 1 ≤ Example.skip := Example.witness.positive
  have hw : n < w :=
    lt_of_le_of_lt Example.witness.small
      (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
        (by decide : 2000002 < (3000000:ℕ))) Example.witness.lower)
  exact ⟨Example.skip+1,n,w,by omega,skip_small,hw,Nat.card_Icc _ _,witness_perfect⟩

#print axioms witness_perfect
#print axioms consecutive_real_squares
#check consecutive_real_squares
end RealAudit
