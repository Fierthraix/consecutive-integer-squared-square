/- Modified 29 December 2026 for the consecutive-square interval construction.
Adapted from Nao Morikawa, PSR-68. See NOTICE and UPSTREAM-LICENSE. -/
import Refinement
import Counting
import Numbers

namespace PSR

open ScaleGrid

private theorem at_corner {r : Rect} {s : Nat} (size : extent r = sq s) :
    square (r.left, r.bottom) s = r := by
  have x := extent_x r
  have y := extent_y r
  rw [size] at x y
  cases r
  simp only [sq] at x y
  simp only [square, Rect.mk.injEq, true_and]
  omega

/-- Recover one coordinate per label, independently of the order of the pieces. -/
theorem coordinates {rs : List Rect} {ss : List Nat}
    (distinct : ss.Nodup) (rows : (rs.map extent).Perm (ss.map sq)) :
    ∃ p : Nat → Int × Int, rs.Perm (ss.map fun s => square (p s) s) := by
  induction ss generalizing rs with
  | nil =>
    have z := rows.length_eq
    simp only [List.length_map] at z
    have nil := List.eq_nil_of_length_eq_zero z
    exact ⟨fun _ => (0,0), by simp [nil]⟩
  | cons s ss ih =>
    rw [List.map_cons] at rows
    obtain ⟨r, rest, picked, extentR, tail⟩ := pull_one rows
    obtain ⟨absent, more⟩ := List.nodup_cons.mp distinct
    obtain ⟨q, perm⟩ := ih more tail
    let p : Nat → Int × Int := fun a => if a = s then (r.left,r.bottom) else q a
    have restEq : (ss.map fun a => square (p a) a) = (ss.map fun a => square (q a) a) := by
      apply List.map_congr_left
      intro a ha
      have ne : a ≠ s := fun e => absent (e ▸ ha)
      simp only [p, ite_eq_right ne]
    refine ⟨p, ?_⟩
    rw [List.map_cons, restEq, show square (p s) s = r from by simpa [p] using at_corner extentR]
    exact picked.trans (perm.cons r)

theorem sizes_distinct (n : Nat) : (sizes n).Nodup := by
  induction n with
  | zero => simp [sizes]
  | succ n ih =>
    rw [sizes_succ, (List.perm_append_singleton _ _).nodup_iff, List.nodup_cons]
    exact ⟨fun h => by have := mem_sizes.mp h; omega, ih⟩

theorem solution_of_fills {n w h : Nat} (p : Fills (frame w h) ((sizes n).map sq)) :
    Solution n w h := by
  obtain ⟨rs, snapshot, cov⟩ := p
  obtain ⟨pos, order⟩ := coordinates (sizes_distinct n) snapshot
  have valid : exact (frame w h) (tiles n pos) := by
    intro u v
    rw [tiles, ← sumAt_perm _ order]
    exact cov u v
  exact ⟨pos, fits_of_exact valid, valid⟩

theorem solution_iff_refinement (n w h : Nat) :
    Solution n w h ↔ Refines [(w,h)] ((sizes n).map sq) := by
  constructor
  · rintro ⟨p, _, cov⟩
    apply Refines.one
    exact ⟨tiles n p, by simp [tiles, List.map_map, Function.comp_def], cov⟩
  · intro ref
    exact solution_of_fills (ref.run (fills_box _))

theorem solution_iff_packing {n w h : Nat} (area : w*h = squareSum n) :
    Solution n w h ↔ ∃ p, Fits n w h p := by
  constructor
  · rintro ⟨p,hp,_⟩
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,hp,exact_of_fits_of_area area hp⟩

/-- Our required side lengths start immediately after the cutoff. -/
def window (n : Nat) := (sizes n).filter fun x => decide (Example.skip < x)

theorem mem_window {x n : Nat} : x ∈ window n ↔ Example.skip < x ∧ x ≤ n := by
  rw [window,List.mem_filter,mem_sizes,decide_eq_true_eq]
  omega

theorem window_distinct (n : Nat) : (window n).Nodup :=
  (sizes_distinct n).sublist List.filter_sublist

def IntervalGoal (n w h : Nat) : Prop := Refines [(w,h)] ((window n).map sq)

namespace Example
def MainClaim : Prop := IntervalGoal n w h

theorem frame_area : w*h + squareSum skip = squareSum n := by
  have e : 6*(w*h) + skip*(skip+1)*(2*skip+1) = n*(n+1)*(2*n+1) := witness.area
  rw [← six_mul_squareSum,← six_mul_squareSum] at e
  omega

set_option exponentiation.threshold 3000000 in
theorem skip_small : skip + 1 < n := by
  have cs : skip < 2^1600000 := witness.short
  have nl : 2^2000000 ≤ n := witness.large
  have d : 2^1600000 < (2:Nat)^2000000 :=
    Nat.pow_lt_pow_right (by decide) (by decide)
  exact Nat.lt_of_le_of_lt cs (Nat.lt_of_lt_of_le d nl)

theorem nondegenerate : 2 ≤ n ∧ 0 < h ∧ h = w := by
  have hp : 0 < h := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) witness.lower
  exact ⟨by have := skip_small; omega,hp,rfl⟩

end Example

#print axioms coordinates
#print axioms Example.frame_area
end PSR
