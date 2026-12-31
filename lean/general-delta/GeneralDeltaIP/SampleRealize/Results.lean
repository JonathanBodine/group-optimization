import GeneralDeltaChallenges.SampleSeries
import GeneralDeltaIP.TrackRamsey.Results

namespace GroupOptimization.GeneralDeltaIP.Sample

open Filter
open scoped Classical

theorem splitMany : Split := by
  intro X p q both
  by_cases yes : many p
  · exact .inl yes
  right
  obtain ⟨n, bad⟩ := not_forall.mp yes
  intro m
  obtain ⟨r, select⟩ := Track.thin (max n m) 2
  obtain ⟨f, h⟩ := both r
  let col (i j) := decide (p (f i, f j))
  obtain ⟨e, same⟩ := select le_rfl (by decide : Fintype.card Bool ≤ 2) col
  let l := Fin.castLE (le_max_left n m)
  let u := Fin.castLE (le_max_right n m)
  refine ⟨f ∘ e ∘ u, ?_⟩
  intro i j ij
  apply (h (e (u i)) (e (u j)) (e.strictMono ij)).resolve_left
  intro found
  apply bad
  refine ⟨f ∘ e ∘ l, ?_⟩
  intro a b ab
  exact of_decide_eq_true ((same (l a) (l b) (u i) (u j) ab ij).trans (decide_eq_true found))

private theorem enlarge {X : Type} {p q : X × X → Prop} (hp : many p)
    (imp : ∀ z, p z → q z) : many q := by
  intro n
  obtain ⟨f, h⟩ := hp n
  exact ⟨f, fun i j ij ↦ imp _ (h i j ij)⟩

private theorem impossible {X : Type} {p : X × X → Prop} (h : ∀ z, ¬p z) : ¬many p := by
  intro all
  obtain ⟨f, hf⟩ := all 2
  exact h _ (hf 0 1 (by decide))

theorem realize : Realize := by
  intro X p hp
  let F : Filter (X × X) :=
    { sets := {S | ¬many (fun z ↦ p z ∧ z ∉ S)}
      univ_sets := impossible (fun _ h ↦ h.2 (Set.mem_univ _))
      sets_of_superset := by
        intro S T h sub big
        exact h (enlarge big (fun _ w ↦ ⟨w.1, fun mem ↦ w.2 (sub mem)⟩))
      inter_sets := by
        intro S T hs ht big
        have union : many (fun z ↦ (p z ∧ z ∉ S) ∨ (p z ∧ z ∉ T)) :=
          enlarge big fun z h ↦ by
            by_cases inside : z ∈ S
            · exact .inr ⟨h.1, fun mem ↦ h.2 ⟨inside, mem⟩⟩
            · exact .inl ⟨h.1, inside⟩
        exact (splitMany union).elim hs ht }
  have proper : F.NeBot := by
    apply neBot_iff.mpr
    intro eq
    have bad : (∅ : Set (X × X)) ∈ F := by rw [eq]; simp
    exact bad (enlarge hp fun _ h ↦ ⟨h, Set.notMem_empty _⟩)
  have good {q : X × X → Prop} (event : ∀ᶠ z in Ultrafilter.of F, q z) : many q := by
    by_contra small
    have miss : ∀ᶠ z in F, ¬q z := by
      intro big
      exact small (enlarge big fun _ h ↦ by_contra h.2)
    obtain ⟨_, hit, no⟩ := (event.and (miss.filter_mono (Ultrafilter.of_le F))).exists
    exact no hit
  have keep : ∀ᶠ z in F, p z := impossible (fun _ h ↦ h.2 h.1)
  exact ⟨⟨Ultrafilter.of F, good⟩, keep.filter_mono (Ultrafilter.of_le F)⟩

end GroupOptimization.GeneralDeltaIP.Sample
