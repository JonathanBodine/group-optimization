import GroupOptimization.FirstAppendices.Necessary

/-!
# Corollary E.3. Three disjoint pairs
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open Monomial

/-- Corollary E.3 (Three disjoint pairs). If E' contains three pairwise disjoint
pairs and their singletons, the family of all Φ(X) has no submodular strict sublevel
representation, even after minimization over finitely many additional bits. -/
theorem threePairs :
  ∀ {η : ℕ} (E' : Finset (Finset (Fin η)))
    (pairs : Fin 3 → Finset (Fin η)) (_disjoint : Pairwise fun i j ↦ Disjoint (pairs i) (pairs j))
    (_hp : ∀ i, pairs i ∈ E' ∧ (pairs i).card = 2)
    (_single : ∀ i, ∀ v ∈ pairs i, {v} ∈ E')
    (U : Type) [DecidableEq U] [Fintype U],
    ¬ ∃ f' : Finset (Finset (Fin η)) → Finset U → ℝ, Projects E' f' := by
  intro η E p hd hp hs U _ _
  rw [with_bits]
  intro h
  have split (i) := Finset.card_eq_two.mp (hp i).2
  choose x y hxy he using split
  have mx (i) : x i ∈ p i := by rw [he]; simp
  have my (i) : y i ∈ p i := by rw [he]; simp
  have bad (i) (A) (hA : InMonomialFamily E A)
      (hx : {x i} ∈ A) (hy : {y i} ∈ A) (hn : p i ∉ A) : False := by
    obtain ⟨X, rfl⟩ := hA
    apply hn
    apply Finset.mem_filter.mpr
    refine ⟨(hp i).1, ?_⟩
    rw [he, Finset.insert_subset_iff]
    exact ⟨Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hx).2,
      (Finset.mem_filter.mp hy).2⟩
  let A : Finset (Fin η) := {x 0, y 0, x 1, x 2}
  let B : Finset (Fin η) := {x 0, y 0, y 1, y 2}
  let C : Finset (Fin η) := {x 0, x 1, y 1, x 2}
  let D : Finset (Fin η) := {y 0, x 1, y 1, y 2}
  have mono (X) : InMonomialFamily E (Φ E X) := ⟨X, rfl⟩
  have sep {i j : Fin 3} (hij : i ≠ j) {u v} (hu : u ∈ p i) (hv : v ∈ p j) : u ≠ v :=
    fun e ↦ Finset.disjoint_left.mp (hd hij) (e ▸ hu) hv
  have xx (i j) : x i = x j ↔ i = j := ⟨fun h ↦ by
    by_contra hn; exact sep hn (mx _) (mx _) h, congrArg x⟩
  have yy (i j) : y i = y j ↔ i = j := ⟨fun h ↦ by
    by_contra hn; exact sep hn (my _) (my _) h, congrArg y⟩
  have xy (i j) : x i ≠ y j := by
    by_cases e : i = j
    · exact e ▸ hxy i
    exact sep e (mx _) (my _)
  have yx (i j) := (xy j i).symm
  have sx (i) := hs i _ (mx i)
  have sy (i) := hs i _ (my i)
  rcases four h (mono A) (mono B) (mono C) (mono D) with h|h|h|h
  · apply bad 0 _ h <;>
      simp [Φ, sx, sy, he, Finset.insert_subset_iff, A, B, C, D, xy, yx, xx, yy]
  · apply bad 2 _ h <;>
      simp [Φ, sx, sy, he, Finset.insert_subset_iff, A, B, C, D, xy, yx, xx, yy]
  · apply bad 1 _ h <;>
      simp [Φ, sx, sy, he, Finset.insert_subset_iff, A, B, C, D, xy, yx, xx, yy]
  · apply bad 2 _ h <;>
      simp [Φ, sx, sy, he, Finset.insert_subset_iff, A, B, C, D, xy, yx, xx, yy]

end GroupOptimization.CongruencySubmodular
