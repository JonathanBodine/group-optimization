module

public import GroupOptimization.Local.Optimum

/-!
# Isolating an optimum against deletions

Removing subsets of S interchanges meet and join in the original ring family.
Retaining each support represents the reversed prefix by the removed suffix.
A small cardinality perturbation forces strict optimality against all surviving
nonempty deletions.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] {d : ℕ}
variable {L : Finset (Finset V)} {f : Finset V → ℝ} {M : Menu V G ι d}
variable {S X : Finset V} {J I : Finset ι} {r : G} {a b : ι → G} {p : ι → ℝ}

/-- Deletions that keep the remaining set in the original family. -/
def deletions (L : Finset (Finset V)) (S : Finset V) :=
  S.powerset.filter fun X ↦ S \ X ∈ L

@[simp] theorem mem_deletions : X ∈ deletions L S ↔ X ⊆ S ∧ S \ X ∈ L := by
  simp [deletions]

theorem deletions_ring (hL : UnionInterClosed L) (S : Finset V) : UnionInterClosed (deletions L S) := by
  constructor
  · intro X Y hx hy
    obtain ⟨hxs, hxl⟩ := mem_deletions.mp hx
    obtain ⟨hys, hyl⟩ := mem_deletions.mp hy
    exact mem_deletions.mpr ⟨union_subset hxs hys, by
      rw [sdiff_union_distrib]; exact hL.inter hxl hyl⟩
  intro X Y hx hy
  obtain ⟨hxs, hxl⟩ := mem_deletions.mp hx
  obtain ⟨_, hyl⟩ := mem_deletions.mp hy
  exact mem_deletions.mpr ⟨inter_subset_left.trans hxs, by
    rw [sdiff_inter_distrib_right]; exact hL.union hxl hyl⟩

/-- Real reward used solely in the existence proof for the deletion pins. -/
def removal (f : Finset V → ℝ) (S : Finset V) (ε : ℝ) (X : Finset V) :=
  f S - f (S \ X) + ε * X.card

/-- Reversing a chain preserves comparability, and the perturbation is modular. -/
theorem deletions_pullback (L : Finset (Finset V)) (S : Finset V) (f : Finset V → ℝ) (ε : ℝ) :
    Pullback L (deletions L S) (-f) (removal f S ε) (S \ ·) := by
  refine ⟨fun _ hx ↦ (mem_deletions.mp hx).2,
    fun X Y _ _ ↦ .inr ⟨sdiff_inter_distrib_right .., sdiff_union_distrib ..⟩, ?_, ?_, ?_⟩
  · intro C ho X Y hx hy
    have aux {A B : Finset V} (hb : B ∈ deletions L S)
        (he : (S \ A) ∩ C ⊆ (S \ B) ∩ C) : B ∩ C ⊆ A ∩ C := by
      intro v hv
      obtain ⟨hvb, hvc⟩ := mem_inter.mp hv
      refine mem_inter.mpr ⟨?_, hvc⟩
      by_contra hva
      have h := he (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_deletions.mp hb).1 hvb, hva⟩, hvc⟩)
      exact (mem_sdiff.mp (mem_inter.mp h).1).2 hvb
    exact (ho (mem_deletions.mp hx).2 (mem_deletions.mp hy).2).symm.imp (aux hx) (aux hy)
  · intro X Y _ _ C he
    have aux (A : Finset V) : (S \ A) ∩ C = (S ∩ C) \ (A ∩ C) := by
      ext; simp; tauto
    rw [aux, he, ← aux]
  intro X Y _ _
  have hc : ((X ∪ Y).card : ℝ) + (X ∩ Y).card = (X.card : ℝ) + Y.card := by
    exact_mod_cast card_union_add_card_inter X Y
  simp only [slack, Pi.neg_apply, removal, sdiff_inter_distrib_right, sdiff_union_distrib]
  linarith [congrArg (ε * ·) hc]

end GroupOptimization.Positive.Local
