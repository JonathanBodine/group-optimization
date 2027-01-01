import GeneralDeltaIP.AstraPacking.PosetSums

/-! # Theorem 17.3. A maximal choice of eligible elements -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word

open Finset
open scoped Classical

namespace Pin

variable {G V : Type} [AddCommGroup G] {f : V → G}
  {Y : Finset V} {x : V}


variable [PartialOrder V]

def above (Y : Finset V) (x : V) := ∃ y ∈ Y, y < x

structure Good (f : V → G) (Y : Finset V) : Prop where
  short : Y.card < (sums f Y).card
  anti : ∀ y ∈ Y, ¬above Y y
  top : ∀ x, above Y x → f x ∈ periods (sums f Y)

def eligible (f : V → G) (Y : Finset V) (x : V) : Prop :=
  (∀ y ∈ Y, ¬x ≤ y) ∧ f x ∉ periods (sums f Y)

theorem zero (f : V → G) : Good f ∅ := by
  refine ⟨?_,by simp,by simp [above]⟩
  rw [card_empty]
  exact card_pos.mpr ⟨_,mem.mpr ⟨∅,Finset.Subset.refl _,rfl⟩⟩

theorem grow (h : Good f Y) (e : eligible f Y x)
    (max : ∀ v, x < v → ¬eligible f Y v) : Good f (insert x Y) := by
  have new : x ∉ Y := fun p ↦ e.1 x p le_rfl
  refine ⟨?_,?_,?_⟩
  · rw [card_insert_of_notMem new]
    exact lt_of_le_of_lt h.short (growth new e.2)
  · intro u hu
    rintro ⟨v,hv,lt⟩
    rcases mem_insert.mp hu with rfl|hy
    · rcases mem_insert.mp hv with rfl|hv
      · exact lt_irrefl _ lt
      exact e.2 (h.top _ ⟨_,hv,lt⟩)
    rcases mem_insert.mp hv with rfl|hv
    · exact e.1 _ hy lt.le
    exact h.anti u hy ⟨v,hv,lt⟩
  intro v
  rintro ⟨u,hu,lt⟩
  apply extend new
  rcases mem_insert.mp hu with rfl|hu
  · by_contra bad
    exact max _ lt ⟨fun y hy l ↦ e.1 _ hy (lt.le.trans l),bad⟩
  exact h.top _ ⟨u,hu,lt⟩

theorem finish [Fintype V] (f : V → G) : ∃ Y, Good f Y ∧ ∀ v, ¬eligible f Y v := by
  let A := univ.filter (Good f)
  have empty : ∅ ∈ A := mem_filter.mpr ⟨mem_univ _,zero _⟩
  obtain ⟨Y,p,large⟩ := exists_max_image A Finset.card ⟨∅,empty⟩
  have h := (mem_filter.mp p).2
  refine ⟨Y,h,fun v e ↦ ?_⟩
  obtain ⟨x,ex,top⟩ := Finset.exists_maximal (s := univ.filter (eligible f Y))
    ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have a := (mem_filter.mp ex).2
  have b := grow h a fun w lt u ↦ lt.not_ge (top (mem_filter.mpr ⟨mem_univ _,u⟩) lt.le)
  have c := large _ (mem_filter.mpr ⟨mem_univ _,b⟩)
  rw [card_insert_of_notMem (fun p ↦ a.1 x p le_rfl)] at c
  omega

end Pin

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
