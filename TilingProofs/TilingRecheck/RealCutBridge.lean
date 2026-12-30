import SquareResult
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

/- An explicit order-preserving bijection from Mathlib's real numbers onto the
original proof's rational cuts. This audit takes the published conclusion
itself as input. It is independent of the alternative integer grid proof. -/
namespace RealCutBridge
open PSR PSR.RealCut Set

def cut (x : ℝ) : RealCut where
  lower q := (q : ℝ) < x
  inhabited := exists_rat_lt x
  proper := by
    obtain ⟨q,h⟩ := exists_rat_gt x
    exact ⟨q,not_lt.mpr h.le⟩
  downward := fun h h' => (Rat.cast_le.mpr h).trans_lt h'
  rounded := by
    intro q hq
    obtain ⟨t,l,r⟩ := exists_rat_btwn hq
    exact ⟨t,r,Rat.cast_lt.mp l⟩

theorem cut_le {x y : ℝ} : cut x ≤ cut y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra! hy
    obtain ⟨t,l,r⟩ := exists_rat_btwn hy
    exact l.not_ge (le_of_lt (show (t:ℝ) < y from h t r))
  · exact fun h _ hq => lt_of_lt_of_le hq h

theorem cut_lt {x y : ℝ} : cut x < cut y ↔ x < y := by
  change (¬ cut y ≤ cut x) ↔ x < y
  rw [cut_le,not_le]

theorem cut_int (i : ℤ) : cut (i : ℝ) = endpoint i := by
  apply RealCut.antisymm
  · intro q h
    change (q:ℝ) < (i:ℝ) at h
    change q < (i:ℚ)
    exact Rat.cast_lt.mp (by simpa only [Rat.cast_intCast] using h :
      (q:ℝ) < ((i:ℚ):ℝ))
  · intro q h
    change q < (i:ℚ) at h
    change (q:ℝ) < (i:ℝ)
    simpa only [Rat.cast_intCast] using
      (Rat.cast_lt.mpr h : (q:ℝ) < ((i:ℚ):ℝ))

def trace (d : RealCut) : Set ℝ := {x | ∃ q : ℚ, d.lower q ∧ (q:ℝ) = x}

theorem outside {d : RealCut} {q : ℚ} (hq : ¬ d.lower q) :
    ∀ x ∈ trace d, x ≤ (q:ℝ) := by
  rintro x ⟨r,hr,rfl⟩
  apply Rat.cast_le.mpr
  by_contra! h
  exact hq (d.downward h.le hr)

noncomputable def value (d : RealCut) := sSup (trace d)

theorem cut_value (d : RealCut) : cut (value d) = d := by
  obtain ⟨a,ha⟩ := d.inhabited
  obtain ⟨b,hb⟩ := d.proper
  have ne : (trace d).Nonempty := ⟨a,a,ha,rfl⟩
  have bd : BddAbove (trace d) := ⟨b,outside hb⟩
  apply RealCut.antisymm
  · intro q h
    change (q:ℝ) < sSup (trace d) at h
    by_contra hq
    exact h.not_ge (csSup_le ne (outside hq))
  · intro q h
    obtain ⟨r,hr,lt⟩ := d.rounded h
    exact (Rat.cast_lt.mpr lt).trans_le (le_csSup bd (show (r:ℝ) ∈ trace d from ⟨r,hr,rfl⟩))

theorem value_cut (x : ℝ) : value (cut x) = x :=
  le_antisymm (cut_le.mp (by rw [cut_value]; exact fun _ h => h))
    (cut_le.mp (by rw [cut_value]; exact fun _ h => h))

noncomputable def correspondence : ℝ ≃ RealCut where
  toFun := cut
  invFun := value
  left_inv := value_cut
  right_inv := cut_value

theorem ordered_bijection :
    ∃ f : ℝ ≃ RealCut, (∀ x y, f x ≤ f y ↔ x ≤ y) ∧
      (∀ x y, f x < f y ↔ x < y) ∧ (∀ i : ℤ, f i = endpoint i) :=
  ⟨correspondence, fun _ _ => cut_le, fun _ _ => cut_lt, cut_int⟩

/-- Direct transfer of the final geometric assertions through this bijection. -/
theorem original_on_reals :
    ∃ a n W : ℕ, 1 ≤ a ∧ a+1 < n ∧ 0 < W ∧
    ∃ x y : ℕ → ℤ, ∀ u v : ℝ,
      ((0 ≤ u ∧ u ≤ W ∧ 0 ≤ v ∧ v ≤ W) ↔
        ∃ k, (a < k ∧ k ≤ n) ∧ (x k:ℝ) ≤ u ∧ u ≤ (x k:ℝ) + k ∧
          (y k:ℝ) ≤ v ∧ v ≤ (y k:ℝ) + k) ∧
      (∀ i j, (a < i ∧ i ≤ n) → (a < j ∧ j ≤ n) → i ≠ j →
        ¬ (((x i:ℝ) < u ∧ u < (x i:ℝ)+i ∧ (y i:ℝ) < v ∧ v < (y i:ℝ)+i) ∧
           ((x j:ℝ) < u ∧ u < (x j:ℝ)+j ∧ (y j:ℝ) < v ∧ v < (y j:ℝ)+j))) := by
  obtain ⟨a,n,W,ha,hn,hw,_,x,y,_,_,h⟩ := PSR.Consecutive.square_of_consecutive_squares
  refine ⟨a,n,W,ha,hn,hw,x,y,?_⟩
  intro u v
  simpa only [← cut_int, cut_le, cut_lt, Int.cast_zero, Int.cast_natCast, Int.cast_add]
    using h (cut u) (cut v)

#print axioms ordered_bijection
#print axioms original_on_reals
end RealCutBridge
