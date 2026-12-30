/- Consecutive squares with a nonzero omitted prefix, 29 December 2026.
   Adapted in part from PSR-68 Packing, Boundary and RealRectangle.
   See NOTICE and UPSTREAM-LICENSE for author and source details. -/
import VerifiedTables
import ShelfTransfer
import Continuum

namespace PSR
namespace Consecutive
open ScaleGrid

def intervalTiles (n : Nat) (p : Nat → Int × Int) : List Rect :=
  (window n).map fun s => square (p s) s

def IntervalFits (n w h : Nat) (p : Nat → Int × Int) : Prop :=
  (∀ s, Example.skip < s ∧ s ≤ n → inside (square (p s) s) (frame w h)) ∧
  (∀ s t, Example.skip < s ∧ s ≤ n → Example.skip < t ∧ t ≤ n → s ≠ t →
    apart (square (p s) s) (square (p t) t))

private theorem cells_nonneg (p : Nat → Int × Int) (ss : List Nat) (x y : Int) :
    0 ≤ sumAt (fun z => cellAt z x y) (ss.map fun s => square (p s) s) := by
  induction ss with
  | nil => simp [sumAt]
  | cons a ss ih =>
    simp only [List.map_cons, sumAt]
    have ha := cell_nonneg (square (p a) a) x y
    omega

private theorem cell_le_cells (p : Nat → Int × Int) {ss : List Nat} {s : Nat}
    (hs : s ∈ ss) (x y : Int) :
    cellAt (square (p s) s) x y ≤
      sumAt (fun z => cellAt z x y) (ss.map fun a => square (p a) a) := by
  induction ss with
  | nil => simp at hs
  | cons a ss ih =>
    simp only [List.map_cons, sumAt]
    rcases List.mem_cons.mp hs with rfl | hs
    · have hrest := cells_nonneg p ss x y
      omega
    · have hhead := cell_nonneg (square (p a) a) x y
      have hrest := ih hs
      omega

private theorem two_cells_le_cells (p : Nat → Int × Int) {ss : List Nat} {s t : Nat}
    (hs : s ∈ ss) (ht : t ∈ ss) (hst : s ≠ t) (x y : Int) :
    cellAt (square (p s) s) x y + cellAt (square (p t) t) x y ≤
      sumAt (fun z => cellAt z x y) (ss.map fun a => square (p a) a) := by
  induction ss with
  | nil => simp at hs
  | cons a ss ih =>
    simp only [List.map_cons, sumAt]
    rcases List.mem_cons.mp hs with hsa | hs <;> rcases List.mem_cons.mp ht with hta | ht
    · exact (hst (hsa.trans hta.symm)).elim
    · subst s
      have hrest := cell_le_cells p ht x y
      omega
    · subst t
      have hrest := cell_le_cells p hs x y
      omega
    · have hhead := cell_nonneg (square (p a) a) x y
      have hrest := ih hs ht
      omega

theorem interval_fits {n w h : Nat} {p : Nat → Int × Int}
    (covers : exact (frame w h) (intervalTiles n p)) : IntervalFits n w h p := by
  have includes {s : Nat} (hs : Example.skip < s ∧ s ≤ n) {x y : Int}
      (hits : cellAt (square (p s) s) x y = 1) : cellAt (frame w h) x y = 1 := by
    have lower := cell_le_cells p (mem_window.mpr hs) x y
    change cellAt (square (p s) s) x y ≤ sumAt (fun z => cellAt z x y) (intervalTiles n p) at lower
    rw [covers x y, hits] at lower
    have upper := cell_le_one (frame w h) x y
    omega
  constructor
  · intro s hs
    let a := square (p s) s
    have xPos : a.left < a.right := by
      change (p s).1 < (p s).1 + (s : Int)
      omega
    have yPos : a.bottom < a.top := by
      change (p s).2 < (p s).2 + (s : Int)
      omega
    have hitLower : cellAt a a.left a.bottom = 1 := cell_eq_one.mpr (by omega)
    have hitUpper : cellAt a (a.right - 1) (a.top - 1) = 1 := cell_eq_one.mpr (by omega)
    have lower := cell_eq_one.mp (includes hs hitLower)
    have upper := cell_eq_one.mp (includes hs hitUpper)
    show inside a (frame w h)
    exact ⟨lower.1, by omega, lower.2.2.1, by omega⟩
  · intro s t hs ht hst
    let a := square (p s) s
    let b := square (p t) t
    change apart a b
    apply Classical.byContradiction
    intro overlap
    unfold apart at overlap
    let x := if a.left ≤ b.left then b.left else a.left
    let y := if a.bottom ≤ b.bottom then b.bottom else a.bottom
    have xa : a.left < a.right := by
      change (p s).1 < (p s).1 + (s : Int)
      omega
    have xb : b.left < b.right := by
      change (p t).1 < (p t).1 + (t : Int)
      omega
    have ya : a.bottom < a.top := by
      change (p s).2 < (p s).2 + (s : Int)
      omega
    have yb : b.bottom < b.top := by
      change (p t).2 < (p t).2 + (t : Int)
      omega
    have xBounds : a.left ≤ x ∧ b.left ≤ x ∧ x < a.right ∧ x < b.right := by
      by_cases hleft : a.left ≤ b.left
      · rw [show x = b.left by simp [x, hleft]]
        omega
      · rw [show x = a.left by simp [x, hleft]]
        omega
    have yBounds : a.bottom ≤ y ∧ b.bottom ≤ y ∧ y < a.top ∧ y < b.top := by
      by_cases hbottom : a.bottom ≤ b.bottom
      · rw [show y = b.bottom by simp [y, hbottom]]
        omega
      · rw [show y = a.bottom by simp [y, hbottom]]
        omega
    have hitsA : cellAt a x y = 1 := cell_eq_one.mpr (by omega)
    have hitsB : cellAt b x y = 1 := cell_eq_one.mpr (by omega)
    have lower := two_cells_le_cells p (mem_window.mpr hs) (mem_window.mpr ht) hst x y
    change cellAt a x y + cellAt b x y ≤ sumAt (fun z => cellAt z x y) (intervalTiles n p) at lower
    rw [covers x y, hitsA, hitsB] at lower
    have upper := cell_le_one (frame w h) x y
    omega


open Axis
section
variable {X : Type} [LE X] (a : Axis X)

theorem closed_interval {w h n : Nat} {p : Nat → Int × Int} (wp : 0 < w) (hp : 0 < h)
    (cov : exact (frame w h) (intervalTiles n p)) (x y : X) :
    a.closed (frame w h) x y ↔ ∃ k, (Example.skip < k ∧ k ≤ n) ∧ a.closed (square (p k) k) x y := by
  constructor
  · intro z
    obtain ⟨i,il,ih,ix,xi⟩ := a.closed_cell w wp x z.1 z.2.1
    obtain ⟨j,jl,jh,jy,yj⟩ := a.closed_cell h hp y z.2.2.1 z.2.2.2
    have h1 : cellAt (frame w h) i j = 1 := cell_eq_one.mpr ⟨il,ih,jl,jh⟩
    obtain ⟨r,mem,hit⟩ := find_tile (x:=i) (y:=j) (rs:=intervalTiles n p) (by rw [cov,h1];decide)
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    obtain ⟨l,r,b,t⟩ := cell_eq_one.mp hit
    exact ⟨k,mem_window.mp hk,a.chain (a.embed.mpr l) ix,a.chain xi (a.embed.mpr (by omega)),
      a.chain (a.embed.mpr b) jy,a.chain yj (a.embed.mpr (by omega))⟩
  · rintro ⟨k,hk,z⟩
    exact a.closed_mono ((interval_fits cov).1 k hk) z


end
open Example RealCut

/-- A fixed placement of all squares of sizes skip+1 through n.
Only the stock construction and the shelf calculation enter here. -/
theorem placement :
    ∃ p : Nat → Int × Int,
      IntervalFits n w w p ∧ exact (frame w w) (intervalTiles n p) := by
  have f : Refines [(w,w)] ((window n).map sq) := Fixed.assemble Rim.allShelves
  obtain ⟨rs, snapshot, cov⟩ := f.run (fills_box _)
  obtain ⟨p, order⟩ := coordinates (window_distinct n) snapshot
  have valid : exact (frame w w) (intervalTiles n p) := by
    intro x y
    rw [intervalTiles, ← sumAt_perm _ order]
    exact cov x y
  exact ⟨p,interval_fits valid,valid⟩

/-- A square exactly tiled by one square of each side a+1, ..., n.
The least tile side is at least two, and at least two sizes occur.
The same integer positions witness containment, separation and coverage
of every point of the closed square on the Dedekind real line. -/
theorem square_of_consecutive_squares :
    ∃ a n W : Nat,
    1 ≤ a ∧ a + 1 < n ∧ 0 < W ∧
    6*(W*W) + a*(a+1)*(2*a+1) = n*(n+1)*(2*n+1) ∧
    ∃ x y : Nat → Int,
      (∀ k, a < k ∧ k ≤ n →
        0 ≤ x k ∧ x k + (k:Int) ≤ W ∧ 0 ≤ y k ∧ y k + (k:Int) ≤ W) ∧
      (∀ i j, (a < i ∧ i ≤ n) → (a < j ∧ j ≤ n) → i ≠ j →
        x i + (i:Int) ≤ x j ∨ x j + (j:Int) ≤ x i ∨
        y i + (i:Int) ≤ y j ∨ y j + (j:Int) ≤ y i) ∧
      ∀ u v : RealCut,
        ((endpoint 0 ≤ u ∧ u ≤ endpoint W ∧ endpoint 0 ≤ v ∧ v ≤ endpoint W) ↔
          ∃ k, (a < k ∧ k ≤ n) ∧
            endpoint (x k) ≤ u ∧ u ≤ endpoint (x k + k) ∧
            endpoint (y k) ≤ v ∧ v ≤ endpoint (y k + k)) ∧
        (∀ i j, (a < i ∧ i ≤ n) → (a < j ∧ j ≤ n) → i ≠ j →
          ¬ ((endpoint (x i) < u ∧ u < endpoint (x i + i) ∧
              endpoint (y i) < v ∧ v < endpoint (y i + i)) ∧
             (endpoint (x j) < u ∧ u < endpoint (x j + j) ∧
              endpoint (y j) < v ∧ v < endpoint (y j + j)))) := by
  obtain ⟨p,f,c⟩ := placement
  have hp : 0 < w := nondegenerate.2.1
  refine ⟨Example.skip,n,w,witness.positive,skip_small,hp,witness.area,
    fun i => (p i).1,fun i => (p i).2,f.1,f.2,?_⟩
  intro u v
  exact ⟨closed_interval axis hp hp c u v,
    fun i j hi hj hne => axis.disjoint (f.2 i j hi hj hne) u v⟩

#print axioms placement
#print axioms square_of_consecutive_squares
#check square_of_consecutive_squares
end Consecutive
end PSR
