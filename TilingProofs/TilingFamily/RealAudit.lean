import Packing
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/- An independent geometric interpretation of the integer packing certificate.
There is no reference to the project's RealCut, Axis, or topological lemmas.
All sets and topological interiors here are over Mathlib's real numbers. -/

namespace RealAudit
open Set ScaleGrid PSR

def tile (p : ℕ → ℤ × ℤ) (k : ℕ) : Set (ℝ × ℝ) :=
  Icc ((p k).1 : ℝ) ((p k).1 + (k:ℝ)) ×ˢ Icc ((p k).2 : ℝ) ((p k).2 + (k:ℝ))

def board (w : ℕ) : Set (ℝ × ℝ) := Icc 0 (w : ℝ) ×ˢ Icc 0 (w : ℝ)

def halfTile (p : ℕ → ℤ × ℤ) (k : ℕ) : Set (ℝ × ℝ) :=
  Ico ((p k).1 : ℝ) ((p k).1 + (k:ℝ)) ×ˢ Ico ((p k).2 : ℝ) ((p k).2 + (k:ℝ))

theorem find_index {f : ℕ → ScaleGrid.Rect} {L : List ℕ} {i j : ℤ}
    (hn : sumAt (fun z => cellAt z i j) (L.map f) ≠ 0) :
    ∃ k ∈ L, cellAt (f k) i j = 1 := by
  induction L with
  | nil => exact (hn rfl).elim
  | cons k L ih =>
    by_cases h : cellAt (f k) i j = 1
    · exact ⟨k,by simp,h⟩
    · have hz : cellAt (f k) i j = 0 := by
        unfold cellAt at h ⊢
        split <;> simp_all
      have h' : sumAt (fun z => cellAt z i j) (L.map f) ≠ 0 := by
        simpa only [List.map_cons,sumAt,hz,zero_add] using hn
      obtain ⟨l,hl,hit⟩ := ih h'
      exact ⟨l,List.mem_cons_of_mem _ hl,hit⟩

theorem get_index {p : ℕ → ℤ × ℤ} {w : ℕ} {L : List ℕ}
    (cov : exact (frame w w) (L.map fun k => square (p k) k))
    {i j : ℤ} (hi : 0 ≤ i) (hi' : i < w) (hj : 0 ≤ j) (hj' : j < w) :
    ∃ k ∈ L, (p k).1 ≤ i ∧ i < (p k).1 + k ∧
      (p k).2 ≤ j ∧ j < (p k).2 + k := by
  have hb : cellAt (frame w w) i j = 1 := cell_eq_one.mpr ⟨hi,hi',hj,hj'⟩
  have ht := cov i j
  rw [hb] at ht
  obtain ⟨k,hk,h⟩ := find_index (i:=i) (j:=j) (f:=fun k => square (p k) k)
    (L:=L) (by rw [ht]; decide)
  exact ⟨k,hk,cell_eq_one.mp h⟩

/-- At the far edge use the preceding cell, otherwise the floor. -/
theorem closed_cell {w : ℕ} (hw : 0 < w) {x : ℝ} (hx : x ∈ Icc 0 (w:ℝ)) :
    ∃ i : ℤ, 0 ≤ i ∧ i < w ∧ (i:ℝ) ≤ x ∧ x ≤ (i:ℝ)+1 := by
  rcases hx.2.eq_or_lt with h|h
  · subst x
    refine ⟨(w:ℤ)-1,by omega,by omega,?_,?_⟩ <;> push_cast <;> linarith
  · exact ⟨⌊x⌋,Int.floor_nonneg.mpr hx.1,Int.floor_lt.mpr (by simpa using h),
      Int.floor_le x,(Int.lt_floor_add_one x).le⟩

theorem closed_cover {p : ℕ → ℤ × ℤ} {w : ℕ} {L : List ℕ} (hw : 0 < w)
    (fit : ∀ k ∈ L, inside (square (p k) k) (frame w w))
    (cov : exact (frame w w) (L.map fun k => square (p k) k)) :
    (⋃ k ∈ L, tile p k) = board w := by
  ext pt
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k,hk,⟨a,b⟩,⟨c,d⟩⟩
    have h : 0 ≤ (p k).1 ∧ (p k).1 + k ≤ w ∧ 0 ≤ (p k).2 ∧ (p k).2 + k ≤ w := fit k hk
    exact ⟨⟨le_trans (by exact_mod_cast h.1) a,le_trans b (by exact_mod_cast h.2.1)⟩,
      ⟨le_trans (by exact_mod_cast h.2.2.1) c,le_trans d (by exact_mod_cast h.2.2.2)⟩⟩
  · intro h
    obtain ⟨i,hi,hi',l,r⟩ := closed_cell hw h.1
    obtain ⟨j,hj,hj',d,t⟩ := closed_cell hw h.2
    obtain ⟨k,hk,a,b,c,e⟩ := get_index cov hi hi' hj hj'
    have hb : i+1 ≤ (p k).1 + k := by omega
    have he : j+1 ≤ (p k).2 + k := by omega
    exact ⟨k,hk,⟨le_trans (by exact_mod_cast a) l,le_trans r (by exact_mod_cast hb)⟩,
      ⟨le_trans (by exact_mod_cast c) d,le_trans t (by exact_mod_cast he)⟩⟩

theorem half_unique {p : ℕ → ℤ × ℤ} {k l : ℕ}
    (sep : apart (square (p k) k) (square (p l) l)) :
    Disjoint (halfTile p k) (halfTile p l) := by
  change (p k).1 + k ≤ (p l).1 ∨ (p l).1 + l ≤ (p k).1 ∨
    (p k).2 + k ≤ (p l).2 ∨ (p l).2 + l ≤ (p k).2 at sep
  rw [Set.disjoint_left]
  rintro pt ⟨⟨hx,hx'⟩,hy,hy'⟩ ⟨⟨gx,gx'⟩,gy,gy'⟩
  rcases sep with e|e|e|e
  · exact hx'.not_ge (le_trans (by exact_mod_cast e) gx)
  · exact gx'.not_ge (le_trans (by exact_mod_cast e) hx)
  · exact hy'.not_ge (le_trans (by exact_mod_cast e) gy)
  · exact gy'.not_ge (le_trans (by exact_mod_cast e) hy)

theorem interior_sub_half (p : ℕ → ℤ × ℤ) (k : ℕ) :
    interior (tile p k) ⊆ halfTile p k := by
  rw [tile,interior_prod_eq,interior_Icc,interior_Icc]
  rintro pt ⟨⟨hx,hx'⟩,hy,hy'⟩
  exact ⟨⟨hx.le,hx'⟩,hy.le,hy'⟩

theorem half_partition {p : ℕ → ℤ × ℤ} {w : ℕ} {L : List ℕ}
    (sep : ∀ k ∈ L, ∀ l ∈ L, k ≠ l → apart (square (p k) k) (square (p l) l))
    (cov : exact (frame w w) (L.map fun k => square (p k) k)) :
    ∀ pt ∈ Ico 0 (w:ℝ) ×ˢ Ico 0 (w:ℝ), ∃! k, k ∈ L ∧ pt ∈ halfTile p k := by
  rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,hy,hy'⟩
  have hi : ⌊x⌋ < (w:ℤ) := Int.floor_lt.mpr (by simpa using hx')
  have hj : ⌊y⌋ < (w:ℤ) := Int.floor_lt.mpr (by simpa using hy')
  obtain ⟨k,hk,a,b,c,d⟩ := get_index cov (Int.floor_nonneg.mpr hx) hi (Int.floor_nonneg.mpr hy) hj
  have ht : (x,y) ∈ halfTile p k := by
    refine ⟨⟨le_trans (by exact_mod_cast a) (Int.floor_le x),?_⟩,
      le_trans (by exact_mod_cast c) (Int.floor_le y),?_⟩
    · simpa using (Int.floor_lt.mp b)
    · simpa using (Int.floor_lt.mp d)
  refine ⟨k,⟨hk,ht⟩,?_⟩
  rintro l ⟨hl,he⟩
  by_contra h
  exact Set.disjoint_left.mp (half_unique (sep l hl k hk h)) he ht

theorem interior_disjoint {p : ℕ → ℤ × ℤ} {k l : ℕ}
    (sep : apart (square (p k) k) (square (p l) l)) :
    Disjoint (interior (tile p k)) (interior (tile p l)) :=
  (half_unique sep).mono (interior_sub_half _ _) (interior_sub_half _ _)


def active (p : ℕ → ℤ × ℤ) (i j : ℤ) (k : ℕ) : Bool :=
  decide (cellAt (square (p k) k) i j = 1)

theorem count_at (p : ℕ → ℤ × ℤ) (i j : ℤ) (L : List ℕ) :
    ((L.filter (active p i j)).length : ℤ) =
    sumAt (fun r => cellAt r i j) (L.map fun k => square (p k) k) := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    by_cases h : cellAt (square (p k) k) i j = 1
    · have hm : active p i j k = true := by simp [active,h]
      simp only [List.filter_cons,hm,ite_true,List.length_cons,Int.natCast_add,
        Int.natCast_one,ih,List.map_cons,sumAt,h,add_comm]
    · have hm : active p i j k ≠ true := by simp [active,h]
      have hz : cellAt (square (p k) k) i j = 0 := by
        unfold cellAt at h ⊢
        split <;> simp_all
      simp only [List.filter_cons,ite_eq_right hm,ih,List.map_cons,sumAt,hz,zero_add]

theorem hit_unique {p : ℕ → ℤ × ℤ} {w : ℕ} {L : List ℕ}
    (cov : exact (frame w w) (L.map fun k => square (p k) k))
    {i j : ℤ} {k : ℕ} (hk : k ∈ L) (hit : cellAt (square (p k) k) i j = 1) :
    (0 ≤ i ∧ i < w ∧ 0 ≤ j ∧ j < w) ∧
    (∀ l ∈ L, cellAt (square (p l) l) i j = 1 → l = k) := by
  let S := L.filter (active p i j)
  have hh : k ∈ S := List.mem_filter.mpr ⟨hk,by simp [active,hit]⟩
  have hp : 0 < S.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hh)
  have hx : (S.length : ℤ) = cellAt (frame w w) i j := (count_at _ _ _ _).trans (cov i j)
  have hl : cellAt (frame w w) i j ≤ 1 := by unfold cellAt; split <;> omega
  have one : S.length = 1 := by omega
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp one
  rw [hz,List.mem_singleton] at hh
  refine ⟨cell_eq_one.mp (by omega : cellAt (frame w w) i j = 1),?_⟩
  intro l hl' he
  have hn : l ∈ S := List.mem_filter.mpr ⟨hl',by simp [active,he]⟩
  rw [hz,List.mem_singleton] at hn
  exact hn.trans hh.symm

theorem contained {p : ℕ → ℤ × ℤ} {w : ℕ} {L : List ℕ}
    (cov : exact (frame w w) (L.map fun k => square (p k) k))
    {k : ℕ} (hk : k ∈ L) (hp : 0 < k) :
    inside (square (p k) k) (frame w w) := by
  let r := square (p k) k
  have hr : r.left < r.right ∧ r.bottom < r.top := by simp [r,square,hp]
  have h1 := (hit_unique cov hk (cell_eq_one.mpr
    (by omega : r.left ≤ r.left ∧ r.left < r.right ∧ r.bottom ≤ r.bottom ∧ r.bottom < r.top))).1
  have h2 := (hit_unique cov hk (cell_eq_one.mpr
    (by omega : r.left ≤ r.right-1 ∧ r.right-1 < r.right ∧ r.bottom ≤ r.top-1 ∧ r.top-1 < r.top))).1
  change 0 ≤ r.left ∧ r.right ≤ w ∧ 0 ≤ r.bottom ∧ r.top ≤ w
  omega

theorem separated {p : ℕ → ℤ × ℤ} {w : ℕ} {L : List ℕ}
    (cov : exact (frame w w) (L.map fun k => square (p k) k))
    {k l : ℕ} (hk : k ∈ L) (hl : l ∈ L) (hp : 0 < k) (hq : 0 < l) (hne : k ≠ l) :
    apart (square (p k) k) (square (p l) l) := by
  let a := square (p k) k
  let b := square (p l) l
  have ha : a.left < a.right ∧ a.bottom < a.top := by simp [a,square,hp]
  have hb : b.left < b.right ∧ b.bottom < b.top := by simp [b,square,hq]
  change apart a b
  unfold apart
  by_contra he
  let i := max a.left b.left
  let j := max a.bottom b.bottom
  have h1 : cellAt a i j = 1 := cell_eq_one.mpr (by unfold i j; omega)
  have h2 : cellAt b i j = 1 := cell_eq_one.mpr (by unfold i j; omega)
  exact hne ((hit_unique cov hl h2).2 k hk h1)


theorem positive_interior {p : ℕ → ℤ × ℤ} {k : ℕ} (hk : 0 < k) :
    (interior (tile p k)).Nonempty := by
  rw [tile,interior_prod_eq,interior_Icc,interior_Icc]
  have hp : (0:ℝ)<k := by exact_mod_cast hk
  refine ⟨((p k).1 + (k:ℝ)/2,(p k).2 + (k:ℝ)/2),?_⟩
  simp only [mem_prod,mem_Ioo]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- Tiling is stated with standard Mathlib sets and the usual topology on ℝ × ℝ.
The extra half-open assertion fixes an unambiguous convention even on internal edges. -/
def Perfect (a n w : ℕ) (p : ℕ → ℤ × ℤ) : Prop :=
  ((⋃ k ∈ Icc a n, tile p k) = board w) ∧
  (Icc a n).PairwiseDisjoint (fun k => interior (tile p k)) ∧
  InjOn (tile p) (Icc a n) ∧
  (∀ k ∈ Icc a n, (interior (tile p k)).Nonempty) ∧
  (∀ pt ∈ Ico 0 (w:ℝ) ×ˢ Ico 0 (w:ℝ), ∃! k, k ∈ Icc a n ∧ pt ∈ halfTile p k)

/-- A grid-to-geometry theorem independent of the Diophantine construction. -/
theorem realize {p : ℕ → ℤ × ℤ} {a n w : ℕ} {L : List ℕ} (ha : 0 < a) (hw : 0 < w)
    (labels : ∀ k, k ∈ L ↔ k ∈ Icc a n)
    (cov : exact (frame w w) (L.map fun k => square (p k) k)) :
    Perfect a n w p := by
  have hp (k) (hk : k ∈ L) : 0 < k := ha.trans_le ((labels k).mp hk).1
  have hs (k) (hk : k ∈ L) (l) (hl : l ∈ L) :=
    separated cov hk hl (hp k hk) (hp l hl)
  have hd : (Icc a n).PairwiseDisjoint (fun k => interior (tile p k)) := by
    intro k hk l hl hne
    exact interior_disjoint (hs k ((labels k).mpr hk) l ((labels l).mpr hl) hne)
  refine ⟨?_,hd,?_,fun k hk => positive_interior (ha.trans_le hk.1),?_⟩
  · have h := closed_cover hw (fun k hk => contained cov hk (hp k hk)) cov
    simpa only [labels] using h
  · intro k hk l hl eq
    exact Set.pairwiseDisjoint_iff.mp hd hk hl (by
      obtain ⟨z,hz⟩ := positive_interior (p := p) (ha.trans_le hk.1)
      exact ⟨z,hz,eq ▸ hz⟩)
  · simpa only [labels] using half_partition hs cov

#print axioms realize

end RealAudit
