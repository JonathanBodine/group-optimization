import GeneralDeltaIP.MixedDifference.Support

/-! # Separate additivity on the subslots of a disjoint domain -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V I K : Type} [DecidableEq V] [DecidableEq I] [AddCommGroup K]
variable {d : ℕ} {f : Finset V → K} {B : Finset V} {J : Finset I} {D : I → Finset V}

omit [DecidableEq V] [DecidableEq I] in
theorem Apart.mono {E : I → Finset V} (ha : Apart J D) (he : ∀ i, E i ⊆ D i) :
    Apart J E := fun i hi j hj hn => (ha i hi j hj hn).mono (he _) (he _)

omit [DecidableEq V] [DecidableEq I] in
theorem Hits.mono {E : I → Finset V} {S : Finset V}
    (h : Hits J E S) (he : ∀ i, E i ⊆ D i) : Hits J D S := by
  intro i hi
  obtain ⟨x,hx,he'⟩ := h i hi
  exact ⟨x,hx,he _ he'⟩

variable [Fintype I]

omit [DecidableEq I] in
private theorem hit_unique {S : Finset V} {v : I → V}
    (hv : ∀ i, S ∩ D i = {v i}) (X : I → Finset V) :
    Hits univ (fun j => D j ∩ X j) S ↔ ∀ i, v i ∈ X i := by
  constructor
  · intro h i
    obtain ⟨x,hx,hd⟩ := h i (mem_univ _)
    obtain ⟨hd,h'⟩ := mem_inter.mp hd
    have : x ∈ S ∩ D i := mem_inter.mpr ⟨hx,hd⟩
    rw [hv, mem_singleton] at this
    rwa [← this]
  intro h i _
  have hh : v i ∈ S ∩ D i := by simp [hv]
  exact ⟨v i, (mem_inter.mp hh).1, mem_inter.mpr ⟨(mem_inter.mp hh).2,h i⟩⟩

private theorem point_sum (v : I → V) (k : K) :
    SeparateSum (fun X => if ∀ j, v j ∈ X j then k else 0) := by
  intro X i
  by_cases hi : v i ∈ X i
  · rw [sum_eq_single_of_mem (v i) hi]
    · have h : (∀ j, v j ∈ Function.update X i {v i} j) ↔ (∀ j, v j ∈ X j) := by
        constructor <;> intro hh j
        · by_cases hj : j = i
          · exact hj.symm ▸ hi
          simpa [Function.update_of_ne hj] using hh j
        by_cases hj : j = i
        · simp [hj]
        simpa [Function.update_of_ne hj] using hh j
      simp only [h]
    intro b _ h
    exact ite_eq_right fun hh => h ((show v i = b by simpa using hh i).symm)
  rw [sum_eq_zero]
  · exact ite_eq_right fun h => hi (h i)
  intro b hb
  apply ite_eq_right
  intro hh
  have he : v i = b := by simpa using hh i
  exact hi (he.symm ▸ hb)

private theorem term_sum {w : Finset V → K} (ha : Apart univ D)
    (hw : OrderBound (Fintype.card I) w) (S : Finset V) :
    SeparateSum (fun X => if Hits univ (fun i => D i ∩ X i) S then w S else 0) := by
  by_cases h : Hits univ D S
  · by_cases hn : S.card ≤ Fintype.card I
    · have he := ((h.count ha).2 (by simpa using hn)).2
      choose v hv using fun i => he i (mem_univ i)
      intro X i
      simp only [hit_unique hv]
      exact point_sum v (w S) X i
    intro X i
    simp [hw S (lt_of_not_ge hn)]
  have hh (X : I → Finset V) : ¬ Hits univ (fun i => D i ∩ X i) S :=
    fun hn => h (hn.mono fun _ => inter_subset_left)
  intro X i
  simp [hh]

theorem topAdditive : TopAdditive := by
  intro V I K _ _ _ _ f D hf ha X i
  obtain ⟨w, hw, he⟩ := hf
  have eqn (Y : I → Finset V) :
      top f (fun j => D j ∩ Y j) =
        ∑ S ∈ (univ.biUnion D).powerset,
          if Hits univ (fun j => D j ∩ Y j) S then w S else 0 := by
    have hh : ∀ j, D j ∩ Y j ⊆ univ.biUnion D := fun j =>
      inter_subset_left.trans (subset_biUnion_of_mem D (mem_univ j))
    rw [← anchorFree (show Degree (Fintype.card I) f from ⟨w,hw,he⟩)
      (ha.mono fun _ => inter_subset_left) hh, funext he, sift]
  simp only [eqn]
  rw [sum_comm (s := X i)]
  exact sum_congr rfl fun S _ => term_sum ha hw S X i

end GroupOptimization.GeneralDeltaIP.PolyHit
