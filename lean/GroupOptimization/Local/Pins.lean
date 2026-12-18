module

public import GroupOptimization.Local.Basic

/-!
# Fixing local table patterns

A single exclusion prevents a prefix from growing, and a single inclusion prevents
it from shrinking. It suffices that all realized traces on the support are nested.
The pins are existential witnesses used in proofs of enumeration depth.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] {d : ℕ}
variable {D : Finset (Finset V)} {C Y X A B : Finset V}

/-- A first omitted element, when a longer prefix is possible. -/
theorem Ordered.upper (ho : Ordered D C) (Y : Finset V) :
    ∃ P : Finset V, P.card ≤ 1 ∧ Disjoint Y P ∧
      ∀ X ∈ D, Disjoint X P ↔ X ∩ C ⊆ Y ∩ C := by
  let E := D.filter fun X ↦ ¬ X ∩ C ⊆ Y ∩ C
  by_cases hn : E.Nonempty
  · obtain ⟨A, ha, hmin⟩ := E.exists_min_image (fun X ↦ (X ∩ C).card) hn
    obtain ⟨had, hbad⟩ := mem_filter.mp ha
    obtain ⟨v, hva, hvc⟩ := Finset.not_subset.mp hbad
    have hvc' := (mem_inter.mp hva).2
    have hvy : v ∉ Y := fun h ↦ hvc (mem_inter.mpr ⟨h, hvc'⟩)
    refine ⟨{v}, by simp, by simpa using hvy, fun X hx ↦ ⟨?_, ?_⟩⟩
    · intro hd
      by_contra hfail
      have hle := hmin X (mem_filter.mpr ⟨hx, hfail⟩)
      have hs : A ∩ C ⊆ X ∩ C := (ho had hx).elim id fun h ↦
        (eq_of_subset_of_card_le h hle).ge
      exact disjoint_left.mp hd (mem_inter.mp (hs hva)).1 (mem_singleton_self _)
    intro hs
    exact disjoint_singleton_right.mpr (fun h ↦ hvc (hs (mem_inter.mpr ⟨h, hvc'⟩)))
  exact ⟨∅, by simp, by simp, fun X hx ↦
    ⟨fun _ ↦ of_not_not (fun h ↦ hn ⟨X, mem_filter.mpr ⟨hx, h⟩⟩), fun _ ↦ by simp⟩⟩

/-- A last selected element, when a shorter prefix is possible. -/
theorem Ordered.lower (ho : Ordered D C) (Y : Finset V) :
    ∃ P : Finset V, P.card ≤ 1 ∧ P ⊆ Y ∧
      ∀ X ∈ D, P ⊆ X ↔ Y ∩ C ⊆ X ∩ C := by
  let E := D.filter fun X ↦ ¬ Y ∩ C ⊆ X ∩ C
  by_cases hn : E.Nonempty
  · obtain ⟨A, ha, hmax⟩ := E.exists_max_image (fun X ↦ (X ∩ C).card) hn
    obtain ⟨had, hbad⟩ := mem_filter.mp ha
    obtain ⟨v, hvy, hvc⟩ := Finset.not_subset.mp hbad
    have hvc' := (mem_inter.mp hvy).2
    refine ⟨{v}, by simp, singleton_subset_iff.mpr (mem_inter.mp hvy).1,
      fun X hx ↦ ⟨?_, fun h ↦ singleton_subset_iff.mpr (mem_inter.mp (h hvy)).1⟩⟩
    intro hs
    by_contra hfail
    have hle := hmax X (mem_filter.mpr ⟨hx, hfail⟩)
    have hsub : X ∩ C ⊆ A ∩ C := (ho hx had).elim id fun h ↦
      (eq_of_subset_of_card_le h hle).ge
    exact hvc (hsub (mem_inter.mpr ⟨singleton_subset_iff.mp hs, hvc'⟩))
  exact ⟨∅, by simp, empty_subset _, fun X hx ↦
    ⟨fun _ ↦ of_not_not (fun h ↦ hn ⟨X, mem_filter.mpr ⟨hx, h⟩⟩), fun _ ↦ empty_subset _⟩⟩

namespace Menu

variable {M : Menu V G ι d} {I J : Finset ι} {j : ι} {F : Finset V → ℝ}

theorem Same.symm (h : M.Same j Y X) : M.Same j X Y := fun i ↦ (h i).symm

theorem Same.trans (h : M.Same j A B) (h' : M.Same j B X) : M.Same j A X :=
  fun i ↦ (h i).trans (h' i)

theorem Same.inter (h : M.Same j A B) (h' : M.Same j X Y) :
    M.Same j (A ∩ X) (B ∩ Y) := by
  intro i
  have he (U W : Finset V) : U ∩ W ∩ M.chain j i =
      U ∩ M.chain j i ∩ (W ∩ M.chain j i) := by
    ext; simp
  rw [he, h i, h' i, ← he]

theorem Same.union (h : M.Same j A B) (h' : M.Same j X Y) :
    M.Same j (A ∪ X) (B ∪ Y) := by
  intro i
  rw [union_inter_distrib_right, h i, h' i, ← union_inter_distrib_right]

/-- One inclusion and one exclusion per observed chain freeze all the selected
tables. For extensions of Y the inclusions are automatic. -/
theorem Valid.pins [AddCommGroup G] (h : M.Valid D J F) (hi : I ⊆ J) (Y : Finset V) :
    ∃ P Q : Finset V, P.card ≤ d * I.card ∧ Q.card ≤ d * I.card ∧ P ⊆ Y ∧ Disjoint Y Q ∧
      ∀ ⦃X⦄, X ∈ D → P ⊆ X → Disjoint X Q → ∀ j ∈ I, M.Same j X Y := by
  let E := I ×ˢ (univ : Finset (Fin d))
  have ord (t : ↥E) := h.ordered t.val.1 (hi (mem_product.mp t.property).1) t.val.2
  choose P hp hpy hlo using fun t ↦ (ord t).lower Y
  choose Q hq hqy hhi using fun t ↦ (ord t).upper Y
  have hc (W : ↥E → Finset V) (hw : ∀ t, (W t).card ≤ 1) :
      (E.attach.biUnion W).card ≤ d * I.card := by
    simpa [E, Nat.mul_comm] using card_biUnion_le_card_mul E.attach W 1 (fun t _ ↦ hw t)
  refine ⟨E.attach.biUnion P, E.attach.biUnion Q, hc P hp, hc Q hq, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨t, _, ht⟩ := mem_biUnion.mp hv
    exact hpy t ht
  · exact (disjoint_biUnion_right _ _ _).mpr fun t _ ↦ hqy t
  intro X hx hs hd j hj i
  let t : ↥E := ⟨(j, i), mem_product.mpr ⟨hj, mem_univ _⟩⟩
  have hpx : P t ⊆ X := fun v hv ↦ hs (mem_biUnion.mpr ⟨t, mem_attach _ _, hv⟩)
  have hqx : Disjoint X (Q t) := (disjoint_biUnion_right _ _ _).mp hd _ (mem_attach _ _)
  exact Subset.antisymm ((hhi t X hx).mp hqx) ((hlo t X hx).mp hpx)

end Menu

end GroupOptimization.Positive.Local
