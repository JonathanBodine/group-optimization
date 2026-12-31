import GeneralDeltaChallenges.LaneSelection

/-! # Ordering pairs by their smaller endpoint on one line -/

namespace GroupOptimization.GeneralDeltaIP.Flow.PureOrder

open Finset

variable {m w n : ℕ} {M : Ports m w} {d : Bool} {x y z : Fin w}

/-- Coordinates of one pair, irrespective of the original order of the ports. -/
def Paired (M : Ports m w) (d : Bool) (x y : Fin w) : Prop :=
  ∃ j s, M (j, s) = (d, x) ∧ M (j, !s) = (d, y)

theorem Paired.symm (h : Paired M d x y) : Paired M d y x := by
  obtain ⟨j, s, a, b⟩ := h
  exact ⟨j, !s, b, by simpa using a⟩

theorem Paired.unique (h : Paired M d x y) (g : Paired M d x z) : y = z := by
  obtain ⟨i, s, a, b⟩ := h
  obtain ⟨j, t, c, e⟩ := g
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (M.injective (a.trans c.symm))
  exact (Prod.mk.inj (b.symm.trans e)).2

structure Line (M : Ports m w) (d : Bool) (n : ℕ) where
  lo : Fin n → Fin w
  hi : Fin n → Fin w
  ordered : StrictMono lo
  lt : ∀ i, lo i < hi i
  paired : ∀ i, Paired M d (lo i) (hi i)

theorem Line.ne (L : Line M d n) (i j) : L.hi i ≠ L.lo j := by
  intro eq
  have p : Paired M d (L.lo j) (L.lo i) := eq ▸ (L.paired i).symm
  have rev := p.unique (L.paired j)
  have := L.lt i
  have := L.lt j
  omega

theorem Line.inj (L : Line M d n) : Function.Injective L.hi := by
  intro i j eq
  have p : Paired M d (L.hi j) (L.lo i) := eq ▸ (L.paired i).symm
  exact L.ordered.injective (p.unique (L.paired j).symm)

theorem normalize (M : Ports m w) (d : Bool) :
    Nonempty (Line M d (pureEnds M d).card) := by
  let low (j) := min (M (j, false)).2 (M (j, true)).2
  have lower (j) (hj : j ∈ pureEnds M d) :
      ∃ s y, M (j, s) = (d, low j) ∧ M (j, !s) = (d, y) ∧ low j < y := by
    obtain ⟨left, right⟩ := (mem_filter.mp hj).2
    have ne : (M (j, false)).2 ≠ (M (j, true)).2 := by
      intro eq
      have bad := M.injective (Prod.ext (left.trans right.symm) eq)
      simp at bad
    rcases lt_or_gt_of_ne ne with lt | gt
    · refine ⟨false, (M (j, true)).2, Prod.ext left ?_, Prod.ext right rfl, ?_⟩ <;>
        simp [low, min_eq_left lt.le, lt]
    refine ⟨true, (M (j, false)).2, Prod.ext right ?_, Prod.ext left rfl, ?_⟩ <;>
      simp [low, min_eq_right gt.le, gt]
  let S := (pureEnds M d).image low
  have size : S.card = (pureEnds M d).card := by
    apply card_image_iff.mpr
    intro i hi j hj eq
    obtain ⟨s, _, a, _⟩ := lower i hi
    obtain ⟨t, _, b, _⟩ := lower j hj
    rw [eq] at a
    exact (Prod.mk.inj (M.injective (a.trans b.symm))).1
  let lo := S.orderEmbOfFin size
  have pair (i) : ∃ y, lo i < y ∧ Paired M d (lo i) y := by
    have mem : lo i ∈ S := S.orderEmbOfFin_mem size i
    obtain ⟨j, hj, eq⟩ := mem_image.mp mem
    obtain ⟨s, y, left, right, lt⟩ := lower j hj
    rw [← eq]
    exact ⟨y, lt, j, s, left, right⟩
  choose hi lt paired using pair
  exact ⟨⟨lo, hi, lo.strictMono, lt, paired⟩⟩

end GroupOptimization.GeneralDeltaIP.Flow.PureOrder
