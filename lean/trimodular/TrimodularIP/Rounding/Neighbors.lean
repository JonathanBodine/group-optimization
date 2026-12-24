import TrimodularIP.Rounding.ByProjection
import TrimodularIP.Rounding.Marks

/-!
# No triple of neighbors of one mark (lem:neighbors)

Keep one mark and three of its neighbors. On this face the projection
and two-site minima establish all pairs, reducing to Lemma 5.4.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Sites Sites.Clique Representatives Marked Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)} {X : κ → ι}
  {q : ι → ℤ} {i : κ} {f : Fin 4 → κ}

namespace Neighbors

omit [Fintype κ] in
private theorem label_triple {s : Finset κ} (hs : s.card = 3) (hi : i ∉ s) :
    ∃ f : Fin 4 → κ, Injective f ∧ f 0 = i ∧
      ∀ j, j ∈ s ↔ ∃ a, a ≠ 0 ∧ f a = j := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hs
  simp only [mem_insert, mem_singleton, not_or] at hi
  let f : Fin 4 → κ := ![i,a,b,c]
  refine ⟨f, ?_, rfl, fun j ↦ ?_⟩
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp [f] at h ⊢ <;> grind
  · simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      fin_cases t <;> simp_all [f]

private theorem four_excludes (h : Marked.Bounded V X)
    (hn : ∀ q, Circuit V q → 0 ≤ q → (indices X q).card ≠ 1)
    (hv : UnitSpace V) (hf : Injective f) :
    Excludes (inside V (allowed X (Set.range f))) (X ∘ f) := by
  intro r hr hp
  obtain ⟨hr', hs⟩ := circuit_allowed.mp hr
  have hsum : weight (X ∘ f) r = ∑ k, r (X k) := by
    simp only [weight, Function.comp_apply]
    rw [← sum_image (f := fun j ↦ r (X j)) (g := f) (Set.injOn_of_injective hf)]
    refine sum_subset (subset_univ _) (fun j _ hj ↦ ?_)
    by_contra hne
    obtain ⟨t, rfl⟩ := hs (mem_indices.mpr hne)
    exact hj (mem_image_of_mem _ (mem_univ t))
  rw [hsum, Marked.sum_eq_card hv hr' hp]
  have h1 := hn r hr' hp
  have h3 := h.card_le hv hr' hp
  omega

private theorem pair_restrict (hv : UnitSpace V) (hf : Injective f)
    {j : Fin 4} (hadj : (pairGraph V X (fun _ ↦ True)).Adj (f 0) (f j)) :
    ∃ r, PairRay (inside V (allowed X (Set.range f))) (X ∘ f) 0 j r := by
  obtain ⟨_, r, hr, hp, hs, _⟩ := hadj
  have hm (u : Fin 4) : r (X (f u)) ≠ 0 ↔ u = 0 ∨ u = j := by
    rw [← mem_indices, hs]
    simp [hf.eq_iff]
  refine ⟨r, circuit_allowed.mpr ⟨hr, ?_⟩, hp, fun u ↦ ?_⟩
  · intro k hk
    rw [hs] at hk
    simp only [mem_coe, mem_insert, mem_singleton] at hk
    exact hk.elim (fun e ↦ ⟨0, e.symm⟩) (fun e ↦ ⟨j, e.symm⟩)
  · rw [Function.comp_apply]
    split
    · next h => exact (binary hv hr hp _).resolve_left ((hm _).mpr h)
    · next h => exact not_ne_iff.mp (mt (hm _).mp h)

/-- A forbidden triple gives all six pairs on an explicit coordinate
face, with the four surviving marks necessarily distinct as coordinates. -/
theorem clique_of_triangle (hv : UnitSpace V) (h : Marked.Bounded V X)
    (hn : ∀ q, Circuit V q → 0 ≤ q → (indices X q).card ≠ 1)
    (hq : Circuit V q) (hp : 0 ≤ q) (h3 : (indices X q).card = 3)
    (hnbr : ∀ j ∈ indices X q, (pairGraph V X (fun _ ↦ True)).Adj i j) :
    ∃ (S : Set ι) (m : Fin 4 → ι), UnitSpace (inside V S) ∧ Injective m ∧
      AllPairs (inside V S) m ∧ Excludes (inside V S) m := by
  obtain ⟨f, hf, hf0, hs⟩ := label_triple h3
    (show i ∉ indices X q from fun hi ↦ (hnbr i hi).1 rfl)
  let S := allowed X (Set.range f)
  have hhe := four_excludes h hn hv hf
  have ht : Triangle (inside V S) (X ∘ f) 0 q := by
    have hmem : Circuit (inside V S) q := by
      refine circuit_allowed.mpr ⟨hq, fun j hj ↦ ?_⟩
      obtain ⟨t, _, htf⟩ := (hs j).mp hj
      exact ⟨t, htf⟩
    refine ⟨⟨hmem.elementary.mem, hp⟩, fun j ↦ ?_⟩
    rw [Function.comp_apply]
    split
    · next hj =>
      apply not_ne_iff.mp
      rw [← mem_indices, hs]
      rintro ⟨t, ht, e⟩
      exact ht ((hf e).trans hj)
    · next hj =>
      exact (binary hv hq hp _).resolve_left (mem_indices.mp ((hs _).mpr ⟨j, hj, rfl⟩))
  have hall := all_pairs_by_projection (unit_inside hv S) hhe ht
    (fun e ↦ (abs_le.mp (hv.unit _ hq e)).2)
    (fun j hj ↦ pair_restrict hv hf (by rw [hf0]; exact hnbr _ ((hs _).mpr ⟨j, hj, rfl⟩)))
  exact ⟨S, X ∘ f, unit_inside hv S, injective_of_all_pairs hall, hall, hhe⟩

end Neighbors

/-- The four-mark case of Lemma 5.4. -/
def NoFourMarkClique : Prop :=
  ∀ {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι},
    UnitSpace V → Injective m → AllPairs V m → Excludes V m → False

/-- **No triple of neighbors of one mark** (lem:neighbors), using
the four-mark case of Lemma 5.4. -/
theorem noTripleOfNeighbors (hclique : NoFourMarkClique)
    (hv : UnitSpace V) (h : Marked.Bounded V X)
    (hn : ∀ q, Circuit V q → 0 ≤ q → (indices X q).card ≠ 1)
    (hq : Circuit V q) (hp : 0 ≤ q) (h3 : (indices X q).card = 3) (i : κ) :
    ¬ ∀ j ∈ indices X q, (pairGraph V X (fun _ ↦ True)).Adj i j := by
  intro hnbr
  obtain ⟨_, _, hu, hm, ha, he⟩ := Neighbors.clique_of_triangle hv h hn hq hp h3 hnbr
  exact hclique hu hm ha he

end GroupOptimization.TrimodularIP
