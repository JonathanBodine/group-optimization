import GeneralDeltaIP.GroupReps.Basic

/-! # Representative sections detect every live coordinate

Choose a word witnessing activity with a minimal set of marks outside a
fixed system of representatives. A remaining such mark can be made a
representative instead. If that section misses the coordinate in question,
a word from it cancels this mark without introducing other stray marks.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

theorem coverSupport : CoverSupport := by
  intro E M I _ _ _ T L s r g C grouped j livej
  choose f act inv using grouped.cover
  let D (x : Bits (E ⊕ M)) := support (marks E M x) \ Set.range f
  obtain ⟨x,⟨hx,nz⟩,least⟩ := Set.exists_min_image {x | x ∈ L ∧ x j ≠ 0}
    (fun x ↦ (D x).ncard) (Set.toFinite _) livej
  by_cases sub : support (marks E M x) ⊆ Set.range f
  · exact ⟨f,⟨act,inv⟩,x,mem_restricted.mpr ⟨hx,sub⟩,nz⟩
  obtain ⟨a,ha,out⟩ := Set.not_subset.mp sub
  let t : I → M := update f (g a) a
  have rep : Reps L g t := by
    constructor
    · intro i
      by_cases hi : i = g a
      · rw [hi,show t (g a) = a from update_self ..]
        exact ⟨x,hx,ha⟩
      rw [show t i = f i from update_of_ne hi ..]
      exact act i
    intro i
    by_cases hi : i = g a
    · simp [t,hi]
    rw [show t i = f i from update_of_ne hi ..]
    exact inv i
  refine ⟨t,rep,?_⟩
  have hit : a ∈ active (restricted L (Set.range t)) := by
    rw [(representatives T L s r g C grouped t rep).2.2.2.1]
    exact ⟨g a,update_self ..⟩
  obtain ⟨y,hy,ya⟩ := hit
  refine ⟨y,hy,?_⟩
  intro dead
  obtain ⟨mem,only⟩ := mem_restricted.mp hy
  let k := x (.inr a) / y (.inr a)
  let w := x - k • y
  have zero : w (.inr a) = 0 := by simp [w,k,div_mul_cancel₀ _ ya]
  have small : D w ⊂ D x := by
    constructor
    · rintro b ⟨hb,notin⟩
      refine ⟨?_,notin⟩
      have ne : b ≠ a := by rintro rfl; exact hb zero
      have yb : y (.inr b) = 0 := by
        by_contra hn
        obtain ⟨i,eq⟩ := only hn
        by_cases hi : i = g a
        · exact ne (eq.symm.trans (hi ▸ update_self ..))
        exact notin ⟨i,(update_of_ne hi a f).symm.trans eq⟩
      change x (.inr b) ≠ 0
      change w (.inr b) ≠ 0 at hb
      simpa [w,yb] using hb
    · exact fun h ↦ (h ⟨ha,out⟩).1 zero
  have lower := least w ⟨L.sub_mem hx (L.smul_mem k mem),by simpa [w,dead] using nz⟩
  exact (Set.ncard_lt_ncard small).not_ge lower

end GroupOptimization.GeneralDeltaIP.Relations
