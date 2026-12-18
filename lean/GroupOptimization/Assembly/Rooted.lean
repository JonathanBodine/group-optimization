module

public import Challenges.GroupConstrainedIP.TreeMarkers

/-!
# A rooted tree by its fundamental cuts

The representation does not require consecutive names for vertices
or a preexisting traversal order. A cut is stored as the set of nodes
on the child side of an edge. Connectivity is expressed by propagation
of predicates that agree at both ends of every edge.
-/

@[expose] public section

namespace GroupOptimization.Assembly

open Finset

namespace Rooted

variable {b k : ℕ} (T : Rooted b k)

theorem distinct (e) : T.child e ≠ T.parent e :=
  fun h ↦ T.outside e (h ▸ T.inside e)

theorem not_root (e) : T.child e ≠ T.root :=
  fun h ↦ T.start e (h ▸ T.inside e)

theorem injective : Function.Injective T.child := by
  intro i j eq
  by_contra ne
  have hi : T.child j ∈ T.branch i := eq ▸ T.inside i
  have hj : T.child i ∈ T.branch j := eq.symm ▸ T.inside j
  have h := T.connected (fun v ↦ v ∉ T.branch i ∧ v ∉ T.branch j)
    ⟨T.start _,T.start _⟩ (by
      intro e
      by_cases he : i = e
      · subst e
        simp [(T.cut j i (Ne.symm ne)).mpr hj,hj]
      by_cases he' : j = e
      · subst e
        simp [(T.cut i j ne).mpr hi,hi]
      rw [T.cut i e he,T.cut j e he'])
  exact (h _).1 (T.inside i)

theorem incoming {u} (hu : u ≠ T.root) : ∃ e, T.child e = u := by
  by_contra! no
  have h := T.connected (fun v ↦ v ≠ u ∧ ∀ e, T.parent e = u → v ∉ T.branch e)
    ⟨hu.symm, fun _ _ ↦ T.start _⟩ (by
      intro j
      constructor
      · rintro ⟨hne,h⟩
        exact ⟨no j,fun e he hi ↦ h e he ((T.cut e j (by rintro rfl; contradiction)).mpr hi)⟩
      · rintro ⟨_,h⟩
        have hn : T.parent j ≠ u := fun he ↦ h j he (T.inside j)
        exact ⟨hn, fun e he hi ↦ h e he ((T.cut e j (by rintro rfl; contradiction)).mp hi)⟩)
  exact (h u).1 rfl

theorem siblings {i j} (same : T.parent i = T.parent j) (ne : i ≠ j) :
    Disjoint (T.branch i) (T.branch j) := by
  have hi : T.parent j ∉ T.branch i := same ▸ T.outside i
  have hj : T.parent i ∉ T.branch j := same.symm ▸ T.outside j
  have h := T.connected (fun v ↦ ¬ (v ∈ T.branch i ∧ v ∈ T.branch j))
    (fun hv ↦ T.start _ hv.1) (by
      intro e
      by_cases he : i = e
      · subst e
        rw [T.cut j i (Ne.symm ne)] at hj ⊢
        simp [hj]
      by_cases he' : j = e
      · subst e
        rw [T.cut i j ne] at hi ⊢
        simp [hi]
      rw [T.cut i e he,T.cut j e he'])
  exact disjoint_left.mpr fun v hv hw ↦ h v ⟨hv,hw⟩

theorem nested {i j} (eq : T.child i = T.parent j) : T.branch j ⊆ T.branch i := by
  have ne : i ≠ j := by rintro rfl; exact T.distinct _ eq
  have hi : T.parent j ∈ T.branch i := eq ▸ T.inside i
  have hj : T.child i ∉ T.branch j := eq.symm ▸ T.outside j
  have h := T.connected (fun v ↦ v ∈ T.branch j → v ∈ T.branch i)
    (fun hv ↦ (T.start _ hv).elim) (by
      intro e
      by_cases he : i = e
      · subst e
        rw [T.cut j i (Ne.symm ne)]
        simp [hj]
      by_cases he' : j = e
      · subst e
        rw [T.cut i j ne] at hi ⊢
        simp [hi]
      rw [T.cut i e he,T.cut j e he'])
  exact fun _ ↦ h _

end Rooted

end GroupOptimization.Assembly
