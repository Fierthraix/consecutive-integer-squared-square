import Initial
import SeedBounds
import FamilySquare

namespace Progression
open RealAudit
set_option exponentiation.threshold 3100000

theorem Seed.side_increasing (b : Seed) {s t : ℕ} (h : s < t) : b.W s < b.W t := by
  have kp := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h b.P_low) b.k
  have hh : 0 < b.B s := (Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le
    (b.H_low.trans (Nat.le_add_right _ _))
  have hh' : b.B s ≤ b.B t :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.le
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.le) _))) b.H
  exact (Nat.mul_lt_mul_of_pos_right kp hh).trans_le (Nat.mul_le_mul_left _ hh')

theorem Seed.all (b : Seed) (t : ℕ) (ht : t ≤ 2^150000) :
    2 ≤ b.A t + 1 ∧ b.A t + 1 < b.N t ∧ b.N t < b.W t ∧
    ∃ p, Perfect (b.A t+1) (b.N t) (b.W t) p :=
  all_admissible _ _ _ (b.A_low t) (b.A_high t ht) (b.N_low t)
    (b.N_high t ht) (b.W_low t) (b.W_high t ht) (b.area t)

/-- A finite family with strictly increasing board sides and strictly increasing
numbers of tiles. Sizes are the inclusive intervals [a i,n i]. -/
theorem distinct_real_tilings :
    ∃ a n W : Fin (2^150000 + 1) → ℕ,
      StrictMono W ∧ StrictMono (fun i => (Finset.Icc (a i) (n i)).card) ∧
      ∀ i, 2 ≤ a i ∧ a i < n i ∧ n i < W i ∧ ∃ p, Perfect (a i) (n i) (W i) p := by
  refine ⟨fun i => initial.A i.val + 1, fun i => initial.N i.val,
    fun i => initial.W i.val, ?_, ?_, fun i => initial.all i.val (Nat.le_of_lt_succ i.isLt)⟩
  · intro i j h
    exact initial.side_increasing (show i.val < j.val from h)
  · intro i j h
    simp only [Nat.card_Icc]
    exact initial.distinct (show i.val < j.val from h)

#print axioms distinct_real_tilings
#check distinct_real_tilings
end Progression
