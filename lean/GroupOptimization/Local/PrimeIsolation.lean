module

public import GroupOptimization.Local.Selected
public import GroupOptimization.Local.Deletion

/-!
# Sharp isolation for local p-group choices

Paper I, Proposition C.3. Use the same two covers both to get the
full sharp depth by selecting a single option per pattern and to get
a separate residual bound when paid patterns are already fixed.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset GroupOptimization.GroupSFM GroupOptimization.Positive.Local.Prime
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G]
variable {d p N : ℕ} {L : Finset (Finset V)} {M : Menu V G ι d} {J I : Finset ι}
variable {f : Finset V → ℝ} {S : Finset V} {a : ι → G} {q : ι → ℝ} {r : G}

variable [Fintype V]

/-- The same two uses of a transversal bound suffice with any of the
degree tests. The perturbation is needed only on the deletion side. -/
theorem Minimal.from_covers (hs : M.Minimal L J f r S a q)
    (hL : UnionInterClosed L) (hf : SubmodularOn L f) (hc : ∀ X ∈ L, (M.costs J X).Finite)
    {T : ℕ}
    (cover : ∀ {D : Finset (Finset V)} {F : Finset V → ℝ}, UnionInterClosed D → ∅ ∈ D →
      ∀ {u : Finset V → Finset V}, Pullback L D (-f) F u → RewardSupermodular L (-f) → u ∅ = S →
      (∀ X ∈ D, ∀ b t, M.Choices J (u X) b t → M.value J (u X) b = r →
        (∑ j ∈ J, t j) ≤ (∑ j ∈ J, q j) → F X ≤ 0) →
      ∃ A : Finset V, A.card ≤ T ∧ ∀ X ∈ D, 0 < F X → (X ∩ A).Nonempty) :
    ∃ P Q : Finset V, P ⊆ S ∧ Disjoint S Q ∧
      P.card ≤ T ∧ Q.card ≤ T ∧ LeastOptimizer (pin L P Q) f S := by
  have hneg : RewardSupermodular L (-f) := by
    intro X Y hx hy
    simp only [Pi.neg_apply]
    linarith [hf hx hy]
  obtain ⟨ε, hε, hgap⟩ := hs.gap hc
  have empty : ∅ ∈ deletions L S := by simp [hs.member]
  obtain ⟨P, hp, left⟩ := cover (deletions_ring hL S) empty
      (deletions_pullback L S f ε) hneg sdiff_empty (by
    intro X hx b t ht hr hcost
    have hle := hgap _ (mem_deletions.mp hx).2 b t ht hr sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self (mem_deletions.mp hx).1] at hle
    unfold removal
    linarith)
  let A := fun X ↦ f S - f (S ∪ X)
  have hu : Pullback L (additions L S ∅) (-f) A (S ∪ ·) := by
    refine additions_pullback fun X _ Y _ ↦ ?_
    rw [add_slack]
    simp only [slack, A, Pi.neg_apply]
    linarith
  obtain ⟨Q, hq, right⟩ := cover (additions_ring hL S ∅)
      (empty_additions hs.member _) hu hneg (union_empty _) (by
    intro X hx b t ht hr hcost
    have hle := hs.best _ (hu.maps hx) b t ht hr
    unfold A
    linarith)
  have all (X : Finset V) (hx : X ∈ pin L (P ∩ S) (Q \ S)) :
      f S ≤ f X ∧ (f X ≤ f S → S ⊆ X) := by
    obtain ⟨hxl, hinc, hexc⟩ := mem_pin.mp hx
    have hl : removal f S ε (S \ X) ≤ 0 := by
      by_contra! hpos
      have hm : S \ X ∈ deletions L S :=
        mem_deletions.mpr ⟨sdiff_subset, by rw [sdiff_sdiff_self_left]; exact hL.inter hs.member hxl⟩
      obtain ⟨v, hv⟩ := left _ hm hpos
      obtain ⟨hvs, hvp⟩ := mem_inter.mp hv
      exact (mem_sdiff.mp hvs).2 (hinc (mem_inter.mpr ⟨hvp, (mem_sdiff.mp hvs).1⟩))
    have hr : A (X \ S) ≤ 0 := by
      by_contra! hpos
      have hm : X \ S ∈ additions L S ∅ := mem_additions.mpr
        ⟨sdiff_disjoint, by simp, by rw [union_sdiff_self_eq_union]; exact hL.union hs.member hxl⟩
      obtain ⟨v, hv⟩ := right _ hm hpos
      obtain ⟨hvx, hvq⟩ := mem_inter.mp hv
      exact disjoint_left.mp hexc (mem_sdiff.mp hvx).1
        (mem_sdiff.mpr ⟨hvq, (mem_sdiff.mp hvx).2⟩)
    unfold removal at hl
    unfold A at hr
    rw [sdiff_sdiff_self_left] at hl
    rw [union_sdiff_self_eq_union] at hr
    have hsub := hf hs.member hxl
    have hn : 0 ≤ ε * (S \ X).card := by positivity
    refine ⟨by linarith, fun ht ↦ ?_⟩
    by_contra hbad
    have hpos : (0 : ℝ) < (S \ X).card := by
      exact_mod_cast card_pos.mpr (sdiff_nonempty.mpr hbad)
    linarith [mul_pos hε hpos]
  exact ⟨P ∩ S, Q \ S, inter_subset_right, disjoint_sdiff,
    (card_le_card inter_subset_left).trans hp, (card_le_card sdiff_subset).trans hq,
    ⟨mem_pin.mpr ⟨hs.member, inter_subset_right, disjoint_sdiff⟩, fun X hx ↦ (all X hx).1⟩,
    fun X hx ↦ (all X hx).2⟩

variable [Fact p.Prime]

/-- Proposition C.3, enumeration depth dN without uncrossing. -/
theorem Minimal.prime_isolation (hs : M.Minimal L J f r S a q)
    (H : Filtration p G N) (hd : 1 ≤ d) (hL : UnionInterClosed L)
    (hf : SubmodularOn L f) (h : M.Admissible L J)
    (hc : ∀ X ∈ L, (M.costs J X).Finite) :
    ∃ P Q : Finset V, P ⊆ S ∧ Disjoint S Q ∧
      P.card ≤ d * N ∧ Q.card ≤ d * N ∧ LeastOptimizer (pin L P Q) f S :=
  hs.from_covers hL hf hc fun {_ _} hD h0 {_} hp hF hz ↦
    hs.toMinimum.selected_cover h H hd hD h0 hp hF hz

end GroupOptimization.Positive.Local.Menu
