import GeneralDeltaChallenges.Paper3Spares
import GeneralDeltaIP.RouteFinish.Branches

/-!
# Counting the branches needed by the terminals (Lemma 3.12)

At a stopped instance, only terminals without a singleton branch need a
matched neighbor. At most half the number of terminals belong to the
count of branches with two or more terminals.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Signed Routing Function
open scoped Classical

variable {V I : Type} {G : Net V} {C : I → Set V} {Z : Set V} {t : ℕ}

def missing (C : I → Set V) (Z : Set V) : Set V :=
  {z | z ∈ Z ∧ ∀ i, C i ≠ {z}}

def multiple (C : I → Set V) (Z : Set V) : Set I :=
  {i | (C i ∩ Z).Nontrivial}

theorem count_multiple [Fintype V] [Fintype I]
    (apart : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (Z : Set V) :
    (multiple C Z).ncard * 2 ≤ Z.ncard := by
  have each (i : multiple C Z) : ∃ x ∈ C i.val ∩ Z, ∃ y ∈ C i.val ∩ Z, x ≠ y := i.property
  choose a ha b hb ne using each
  let f : ↥(multiple C Z) × Bool → Z := fun p ↦
    if p.2 then ⟨a p.1, (ha _).2⟩ else ⟨b p.1, (hb _).2⟩
  have mem (p : ↥(multiple C Z) × Bool) : (f p).val ∈ C p.1.val := by
    rcases p with ⟨i, _ | _⟩
    · exact (hb i).1
    exact (ha i).1
  have inj : Injective f := by
    rintro ⟨i,c⟩ ⟨j,d⟩ he
    have eq : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (apart (show i.val ≠ j.val from fun e ↦ h (Subtype.ext e)))
        (mem (i,c)) (he.symm ▸ mem (j,d))
    subst j
    cases c <;> cases d
    · rfl
    · exact (ne i (congrArg Subtype.val he.symm)).elim
    · exact (ne i (congrArg Subtype.val he)).elim
    rfl
  have h := Nat.card_le_card_of_injective f inj
  simpa only [Nat.card_prod, Nat.card_coe_set_eq, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] using h

theorem touch_multiple (ready : Ready G C Z)
    (stop : ∀ u v b, G.adj u v b → ¬ Eligible C Z u v) {i : I} {z : V}
    (hz : z ∈ C i) (hm : z ∈ missing C Z) : i ∈ multiple C Z := by
  by_contra hh
  refine hm.2 i (Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hz))
  intro x hx
  have ht : x ∈ Z := by
    by_contra out
    rcases ready.branch i with conn | reach
    · exact out ((Finish.stationary ready stop out (conn _ hx _ hz)).symm ▸ hm.1)
    obtain ⟨u, hu, p⟩ := reach _ hx
    exact out ((Finish.stationary ready stop out p).symm ▸ hu)
  by_contra h
  exact hh ⟨x, ⟨hx, ht⟩, z, ⟨hz, hm.1⟩, h⟩

variable [Fintype V] [Fintype I]

theorem touch_count (ready : Ready G C Z)
    (stop : ∀ u v b, G.adj u v b → ¬ Eligible C Z u v) :
    {i | ¬Disjoint (C i) Z}.ncard + (missing C Z).ncard ≤ 3 * Z.ncard / 2 := by
  let Y := missing C Z
  have sub : {i | ¬Disjoint (C i) Z} ⊆
      {i | ¬Disjoint (C i) (Z \ Y)} ∪ multiple C Z := by
    intro i hi
    obtain ⟨z, hz, he⟩ := Set.not_disjoint_iff.mp hi
    by_cases hy : z ∈ Y
    · exact .inr (touch_multiple ready stop hz hy)
    exact .inl (Set.not_disjoint_iff.mpr ⟨z,hz,he,hy⟩)
  have bound := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  have small := touched C ready.apart (Z \ Y)
  have many := count_multiple ready.apart Z
  have ys : Y ⊆ Z := fun _ h ↦ h.1
  have total : (Z \ Y).ncard + Y.ncard = Z.ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_left, Set.sdiff_union_of_subset ys]
  change _ + Y.ncard ≤ _
  omega

theorem reserve (ready : Ready G C Z)
    (stop : ∀ u v b, G.adj u v b → ¬ Eligible C Z u v)
    (size : 3 * Z.ncard / 2 + t ≤ Fintype.card I) (H : Set V)
    (hh : H.ncard ≤ (missing C Z).ncard) :
    ∃ f : Fin t ↪ I, ∀ j, Disjoint (C (f j)) (Z ∪ H) := by
  let A := {i | ¬Disjoint (C i) (Z ∪ H)}
  have sub : A ⊆ {i | ¬Disjoint (C i) Z} ∪ {i | ¬Disjoint (C i) H} := by
    intro i hi
    by_cases hz : Disjoint (C i) Z
    · exact .inr (fun h ↦ hi (Disjoint.sup_right hz h))
    exact .inl hz
  have ha := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  have hb := touched C ready.apart H
  have hc := touch_count ready stop
  have sum := Set.ncard_add_ncard_compl A
  rw [Nat.card_eq_fintype_card] at sum
  have le : Fintype.card (Fin t) ≤ Fintype.card ↥(Aᶜ) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  exact ⟨f.trans (Function.Embedding.subtype _), fun j ↦ not_not.mp (f j).property⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
