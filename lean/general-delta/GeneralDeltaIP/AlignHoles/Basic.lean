import GeneralDeltaChallenges.LoosePorts
import GeneralDeltaIP.OddRemnants.Basic

/-! # Removing one arc and extending a cover by a disjoint pair -/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A B X Y : Finset U} {y : U} {σ : U → U}

theorem Covers.add_pairs (cover : Covers E A) (pairs : Pairs E B) (dis : Disjoint A B) :
    Covers E (A ∪ B) := by
  obtain ⟨f, bij, edges⟩ := cover
  obtain ⟨g, paired⟩ := pairs
  let h := fun x ↦ if x ∈ A then f x else g x
  have left (x) (hx : x ∈ A) : h x = f x := ite_eq_left hx
  have right (x) (hx : x ∈ B) : h x = g x :=
    ite_eq_right fun m ↦ disjoint_left.mp dis m hx
  have good (x) (hx : x ∈ A ∪ B) : h x ∈ A ∪ B ∧ E x (h x) := by
    rcases mem_union.mp hx with m | m
    · rw [left x m]
      exact ⟨mem_union_left _ (bij.mapsTo m), edges _ m⟩
    rw [right x m]
    exact ⟨mem_union_right _ (paired x m).1, (paired x m).2.1⟩
  refine ⟨h, ⟨fun x hx ↦ (good x hx).1, ?_, ?_⟩, fun x hx ↦ (good x hx).2⟩
  · intro x hx y hy eq
    rcases mem_union.mp hx with a | a <;> rcases mem_union.mp hy with b | b
    · rw [left _ a, left _ b] at eq
      exact bij.injOn a b eq
    · rw [left _ a, right _ b] at eq
      exact (disjoint_left.mp dis (bij.mapsTo a) (eq.symm ▸ (paired y b).1)).elim
    · rw [right _ a, left _ b] at eq
      exact (disjoint_left.mp dis (bij.mapsTo b) (eq ▸ (paired x a).1)).elim
    rw [right _ a, right _ b] at eq
    exact (paired x a).2.2.symm.trans ((congrArg g eq).trans (paired y b).2.2)
  intro y hy
  rcases mem_union.mp hy with a | b
  · obtain ⟨x, m, e⟩ := bij.surjOn a
    exact ⟨x, mem_union_left _ m, (left _ m).trans e⟩
  obtain ⟨m, _, e⟩ := paired y b
  exact ⟨g y, mem_union_right _ m, (right _ m).trans e⟩

theorem PartialCover.remove (bij : Set.BijOn σ ↑(A \ X) ↑(A \ Y))
    (edges : ∀ x ∈ A \ X, E x (σ x)) (hy : y ∈ A \ X) (miss : y ∈ Y) :
    PartialCover E (A.erase y) X (insert (σ y) (Y.erase y)) := by
  have from_eq : A.erase y \ X = (A \ X).erase y := by ext; simp [and_assoc]
  have to_eq : A.erase y \ insert (σ y) (Y.erase y) = (A \ Y).erase (σ y) := by
    ext x
    by_cases h : x = y
    · subst x
      simp [miss]
    simp [h, and_left_comm]
  unfold PartialCover
  rw [← coe_sdiff, ← coe_sdiff, from_eq, to_eq]
  refine ⟨σ, ⟨?_, ?_, ?_⟩, fun x hx ↦ edges x (mem_erase.mp hx).2⟩
  · intro x hx
    obtain ⟨ne, m⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨fun e ↦ ne (bij.injOn m hy e), bij.mapsTo m⟩
  · exact fun _ a _ b ↦ bij.injOn (mem_erase.mp a).2 (mem_erase.mp b).2
  intro z hz
  obtain ⟨ne, m⟩ := mem_erase.mp hz
  obtain ⟨x, hx, e⟩ := bij.surjOn m
  exact ⟨x, mem_erase.mpr ⟨fun eq ↦ ne (e.symm.trans (congrArg σ eq)), hx⟩, e⟩

end GroupOptimization.GeneralDeltaIP.Flow
