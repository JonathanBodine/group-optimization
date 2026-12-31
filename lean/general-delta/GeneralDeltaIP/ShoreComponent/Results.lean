import GeneralDeltaChallenges.ShoreGroups
import GeneralDeltaIP.PortConnected.Results
import GeneralDeltaIP.Replication.Read
import GeneralDeltaIP.Binary.Projection

namespace GroupOptimization.GeneralDeltaIP.Shore

open Binary DisplayTree
open private indicator_dual from GeneralDeltaIP.PortConnected.Results
open scoped Classical

variable {n : ℕ} {Q : Rational n}

private theorem inter {X Y : Set (Fin n)} (hx : stays Q X) (hy : stays Q Y) :
    stays Q (X ∩ Y) := by
  intro z hz
  have eq : (X ∩ Y).indicator z = X.indicator (Y.indicator z) := by
    funext j
    by_cases h : j ∈ X <;> simp [Set.indicator,h]
  rw [eq]
  exact hx _ (hy z hz)

private theorem complement {X : Set (Fin n)} (hx : stays Q X) : stays Q Xᶜ := by
  intro z hz
  have eq : Xᶜ.indicator z = z - X.indicator z := by
    funext j
    by_cases h : j ∈ X <;> simp [h]
  rw [eq]
  exact Q.sub_mem hz (hx z hz)

private theorem stable (Q : Rational n) (a : Fin n) : stays Q ↑(groupOf Q a) := by
  let sets := {X : Set (Fin n) | a ∈ X ∧ stays Q X}
  have full : Set.univ ∈ sets := ⟨Set.mem_univ _, fun _ h ↦ by simpa using h⟩
  obtain ⟨X,⟨ha,hx⟩,least⟩ := Set.exists_min_image sets Set.ncard sets.toFinite ⟨_,full⟩
  have sub (Y) (hy : stays Q Y) (h : a ∈ Y) : X ⊆ Y := by
    have eq : X ∩ Y = X := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (least _ ⟨⟨ha,h⟩,inter hx hy⟩)
    exact eq ▸ Set.inter_subset_right
  have eq : (groupOf Q a : Set (Fin n)) = X := by
    ext b
    simp only [groupOf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ (h X hx).mp ha
    intro hb Y hy
    exact ⟨fun h ↦ sub Y hy h hb, fun h ↦ by_contra fun hn ↦ sub Yᶜ (complement hy) hn hb h⟩
  rwa [eq]

private theorem lift {X : Finset (Fin n)} (hx : stays Q ↑X) (S : Set (Fin X.card))
    (cut : ∀ z ∈ dual (segment Q X false), S.indicator z ∈ dual (segment Q X false)) :
    stays Q (X.orderEmbOfFin rfl '' S) := by
  intro z hz
  let f := X.orderEmbOfFin rfl
  have onSeg : z ∘ f ∈ segment Q X false :=
    ⟨_,mem_project.mpr ⟨z,hz,rfl⟩,rfl⟩
  have localMem : S.indicator (z ∘ f) ∈ segment Q X false := by
    rw [← dual_dual (segment Q X false)] at onSeg ⊢
    exact indicator_dual cut _ onSeg
  obtain ⟨y,hy,eq⟩ := Replication.mem_copies.mp localMem
  obtain ⟨u,hu,rfl⟩ := mem_project.mp hy
  suffices h : (f '' S).indicator z = (X : Set (Fin n)).indicator u from h.symm ▸ hx u hu
  funext b
  by_cases hb : b ∈ X
  · have ran : Set.range f = (X : Set (Fin n)) := X.range_orderEmbOfFin rfl
    obtain ⟨i,rfl⟩ := ran.ge hb
    rw [Set.indicator_of_mem (show f i ∈ (X : Set (Fin n)) from hb)]
    change _ = u (f i)
    rw [show u (f i) = S.indicator (z ∘ f) i from congrFun eq i]
    simp [Set.indicator, f.injective.mem_set_image]
  have out : b ∉ f '' S := by
    rintro ⟨i,_,rfl⟩
    exact hb (X.orderEmbOfFin_mem rfl i)
  simp [out,hb]

theorem component : Component := by
  intro n Q a
  refine ⟨stable Q a, ?_⟩
  intro S cut
  let X := groupOf Q a
  let f := X.orderEmbOfFin rfl
  have close := lift (stable Q a) S cut
  have rule (j : Fin X.card) : a ∈ f '' S ↔ j ∈ S := by
    have mem : f j ∈ groupOf Q a := X.orderEmbOfFin_mem rfl j
    have h : same Q a (f j) := (Finset.mem_filter.mp mem).2
    exact (h (f '' S) close).trans (f.injective.mem_set_image)
  by_cases hit : a ∈ f '' S
  · exact .inr (Set.eq_univ_of_forall (fun j ↦ (rule j).mp hit))
  exact .inl (Set.eq_empty_of_forall_notMem (fun j h ↦ hit ((rule j).mpr h)))

end GroupOptimization.GeneralDeltaIP.Shore
