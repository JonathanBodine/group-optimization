import TrimodularIP.Sites.Triangles
import TrimodularIP.Representatives.Coordinates

/-!
# Appendix A, restriction to a minimal support

First retain just the chosen four marks, without deleting any unmarked
coordinate. Then minimize the number of active coordinates while retaining
all six pairs. The ray exclusions survive both restrictions.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites.Clique

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι}

/-- Every coordinate that survives on a ray is forced on all witnesses
for at least one of the six colors. -/
def Mandatory (V : Submodule ℝ (ι → ℝ)) (m : Fin 4 → ι) : Prop :=
  ∀ e, (∃ q, Circuit V q ∧ q e ≠ 0) →
    ∃ a b, a ≠ b ∧ ∀ r, PairRay V m a b r → r e ≠ 0

/-- Minimize over coordinate faces, so all unused coordinates can be dropped. -/
theorem minimal_pairs (hv : UnitSpace V) (ha : AllPairs V m) (he : Excludes V m) :
    ∃ S : Set ι, UnitSpace (inside V S) ∧ AllPairs (inside V S) m ∧
      Excludes (inside V S) m ∧ Mandatory (inside V S) m := by
  let P (s : Finset ι) := AllPairs (inside V (s : Set ι)) m
  have hu : P univ := by
    intro a b hab
    obtain ⟨q, hq, hp, hr⟩ := ha a b hab
    exact ⟨q, circuit_restrict hq (by simp), hp, hr⟩
  obtain ⟨S, hs, hmin⟩ := exists_min_image (univ.filter P) Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  refine ⟨S, unit_inside hv _, (mem_filter.mp hs).2, fun q hq ↦ he q (circuit_inside hq), ?_⟩
  rintro e ⟨q, hq, hne⟩
  have heS : e ∈ S := (mem_inside.mp hq.elementary.mem).2 (by simpa using hne)
  by_contra! hn
  have hp : P (S.erase e) := by
    intro a b hab
    obtain ⟨r, hr, hz⟩ := hn a b hab
    refine ⟨r, circuit_restrict (circuit_inside hr.1) ?_, hr.2⟩
    intro i hi
    exact mem_erase.mpr ⟨fun h ↦ hi (h.symm ▸ hz),
      (mem_inside.mp hr.1.elementary.mem).2 (by simpa using hi)⟩
  exact (card_erase_lt_of_mem heS).not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _, hp⟩))

/-- A real two-mark witness on the four-mark face contains a primitive
ray with the same marked support. -/
theorem pair_of_real (hv : UnitSpace V) (he : Excludes V m) {a b : Fin 4} (hab : a ≠ b)
    {x : ι → ℝ} (hx : x ∈ V) (hp : 0 ≤ x)
    (hs : ∀ j, x (m j) ≠ 0 ↔ j = a ∨ j = b) :
    ∃ q, PairRay V m a b q := by
  obtain ⟨q, hq, hc, hne⟩ := conformalAt hv.stable hx ((hs a).mpr (.inl rfl))
  have hn := nonneg_of_conforms hp hc
  have hu (j : Fin 4) : q (m j) = 0 ∨ q (m j) = 1 := by
    have hh := (abs_le.mp (hv.unit q hq (m j))).2
    have hl : 0 ≤ q (m j) := hn _
    omega
  have ha := (hu a).resolve_left hne
  have hz (j : Fin 4) (hj : ¬ (j = a ∨ j = b)) : q (m j) = 0 := by
    have h : x (m j) = 0 := not_ne_iff.mp (mt (hs j).mp hj)
    simpa using (hc (m j)).1 h
  have hb : q (m b) = 1 := by
    apply (hu b).resolve_left
    intro h0
    apply (he q hq hn).1
    unfold weight
    rw [sum_eq_single a]
    · exact ha
    · intro j _ hja
      by_cases hjb : j = b
      · rwa [hjb]
      · exact hz j (not_or.mpr ⟨hja, hjb⟩)
    · simp
  refine ⟨q, hq, hn, fun j ↦ ?_⟩
  split
  · next h => rcases h with rfl | rfl <;> assumption
  · next h => exact hz j h

/-- The initial restriction in Lemma 5.4. The adjacency hypothesis uses
arbitrary real vectors, with no normalization required. -/
theorem restrict_marks (hv : UnitSpace V) (M : Finset ι) (hm : Injective m)
    (hM : ∀ j, m j ∈ M)
    (he : ∀ q, Circuit V q → 0 ≤ q →
      (∑ i ∈ M, q i) ≠ 1 ∧ (∑ i ∈ M, q i) ≠ 4)
    (ha : ∀ a b, a ≠ b → ∃ x ∈ V, 0 ≤ x ∧
      ∀ i ∈ M, x i ≠ 0 ↔ i = m a ∨ i = m b) :
    ∃ W : Submodule ℝ (ι → ℝ), W ≤ V ∧ UnitSpace W ∧ AllPairs W m ∧
      Excludes W m ∧ Mandatory W m := by
  let S := {i | i ∈ M → i ∈ Set.range m}
  have hx : Excludes (inside V S) m := by
    intro q hq hp
    have hs : support q ⊆ S := by simpa using (mem_inside.mp hq.elementary.mem).2
    have hw : weight m q = ∑ i ∈ M, q i := by
      rw [weight, ← sum_image (f := q) (g := m) (Set.injOn_of_injective hm)]
      refine sum_subset (by intro i hi; obtain ⟨j, _, rfl⟩ := mem_image.mp hi; exact hM j)
        (fun i hi hn ↦ ?_)
      by_contra hne
      obtain ⟨j, rfl⟩ := hs hne hi
      exact hn (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    rw [hw]
    exact he q (circuit_inside hq) hp
  have hp : AllPairs (inside V S) m := by
    intro a b hab
    obtain ⟨x, hvx, hn, hs⟩ := ha a b hab
    have hm' : x ∈ inside V S := by
      refine mem_inside.mpr ⟨hvx, fun i hi him ↦ ?_⟩
      rcases (hs i him).mp hi with h | h
      · exact ⟨a, h.symm⟩
      · exact ⟨b, h.symm⟩
    exact pair_of_real (unit_inside hv S) hx hab hm' hn
      (fun j ↦ by simpa [hm.eq_iff] using hs (m j) (hM j))
  obtain ⟨T, ht, hp', he', hm'⟩ := minimal_pairs (unit_inside hv S) hp hx
  exact ⟨_, fun _ h ↦ (mem_inside.mp (mem_inside.mp h).1).1, ht, hp', he', hm'⟩

end GroupOptimization.TrimodularIP.Sites.Clique
