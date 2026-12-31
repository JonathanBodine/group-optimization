import GeneralDeltaChallenges.RailOrient
import GeneralDeltaIP.RailPlanFinish.Results
import GeneralDeltaIP.RailsOrder.Results

/-! # Ordering the first three outputs consistently across groups -/

namespace GroupOptimization.GeneralDeltaIP.RailOrder

open Function Records Rails RailPlan SquareTest Finset

theorem sortThree : SortThree := by
  intro n f inj dir
  let s := univ.image f
  have count : s.card = 3 := (card_image_of_injective _ inj).trans (by simp)
  let sorted := s.orderEmbOfFin count
  have pre (i : Fin 3) : ∃ j, f j = sorted i := by
    obtain ⟨j,_,eq⟩ := mem_image.mp (s.orderEmbOfFin_mem count i)
    exact ⟨j,eq⟩
  choose g read using pre
  have mono : StrictMono (f ∘ g) := by
    intro i j lt
    simp only [comp_apply,read]
    exact sorted.strictMono lt
  have ig : Injective g := fun _ _ eq ↦ mono.injective (congrArg f eq)
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ig)
  cases dir
  · let rev : Equiv.Perm (Fin 3) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
    exact ⟨rev.trans e,fun _ _ lt ↦ mono (Fin.rev_lt_rev.mpr lt)⟩
  · exact ⟨e,fun _ _ lt ↦ mono lt⟩

private theorem item_lt {p : ℕ} (i : Fin p) {x y : Fin 4} (lt : x < y) :
    item i x < item i y := by
  rw [Fin.lt_def]
  simpa [item,finProdFinEquiv] using lt

private theorem moveComparison {R : Type} {n p : ℕ} {v : Fin (p*4) → R → Rim n}
    (ord : Orderly v) (i j : Fin p) (a b : Spot R)
    (lt : group v i a < group v i b) : group v j a < group v j b := by
  rcases a with ⟨s,x⟩
  rcases b with ⟨t,y⟩
  rcases lt_trichotomy s t with st | rfl | ts
  · exact (ord.pair _ _ _ _ (item_lt i st) (item_lt j st) x y).mp lt
  · exact (ord.atOne (item i s) (item j s) x y).mp lt
  · apply lt_of_le_of_ne _ (ord.apart _ _ (item_lt j ts) y x).symm
    exact le_of_not_gt fun gt ↦ lt.not_gt
      ((ord.pair _ _ _ _ (item_lt j ts) (item_lt i ts) y x).mp gt)

theorem propagate : Propagate := by
  intro R n p v ord i f dir sorted j a b lt
  cases dir
  · exact moveComparison ord i j (f b) (f a) (sorted a b lt)
  · exact moveComparison ord i j (f a) (f b) (sorted a b lt)

theorem primaryResult : Primary := by
  intro J n h p P q large
  have eq := (cohorts q.first.col (by omega) q.firstOrdered).1
  obtain ⟨k,a,u,whereAt,inj,works⟩ := RailPlan.top _ (firstTail q) eq
  let i : Fin p := ⟨0,large⟩
  have unique : Injective (group q.first.col i) := by
    rintro ⟨s,x⟩ ⟨t,y⟩ same
    have hit : (item i s,x) = (item i t,y) := q.first.cols same
    obtain ⟨st,xy⟩ := Prod.mk.inj hit
    exact Prod.ext (Prod.mk.inj (finProdFinEquiv.injective st)).2 xy
  obtain ⟨e,sorted⟩ := sortThree _ (unique.comp inj) (forward q.first.col a)
  exact ⟨k,a,u,e,whereAt,works,propagate _ q.firstOrdered i _ _ sorted⟩

end GroupOptimization.GeneralDeltaIP.RailOrder
