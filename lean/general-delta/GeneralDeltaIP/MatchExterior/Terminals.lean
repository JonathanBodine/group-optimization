import GeneralDeltaChallenges.Network
import GeneralDeltaIP.CriticalLift.Sites

/-! # Counting the two classes of terminal readings

Separation makes the two classes disjoint and their union a sheet.
An embedding of the paired ends into these terminals can leave at
most the total defect count unused in either class.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.MatchExterior

open Finset
open scoped Classical

variable {V : Type} {w m n b : ℕ} {τ : Terminals V w} {S : Finset (State V)}

theorem distinct (sep : Separated τ) : Function.Injective τ :=
  fun _ _ e ↦ sep (congrArg Prod.fst e)

theorem opposite (sep : Separated τ) {i j} : mate (τ i) ≠ τ j := by
  intro eq
  have physical := congrArg Prod.fst eq
  have same : i = j := sep physical
  subst j
  exact mate_distinct _ eq

theorem index {x} (hx : x ∈ terminals τ false ∪ terminals τ true) : ∃ a, τ a = x := by
  rcases mem_union.mp hx with h | h <;> obtain ⟨j, _, eq⟩ := mem_image.mp h
  · exact ⟨(false, j), eq⟩
  exact ⟨(true, j), eq⟩

theorem pools (sep : Separated τ) :
    Disjoint (terminals τ false) (terminals τ true) ∧
    Sheet (terminals τ false ∪ terminals τ true) := by
  constructor
  · apply disjoint_left.mpr
    intro x a b
    obtain ⟨i, _, rfl⟩ := mem_image.mp a
    obtain ⟨j, _, eq⟩ := mem_image.mp b
    exact Bool.noConfusion (congrArg Prod.fst (distinct sep eq))
  intro x hx hm
  obtain ⟨i, rfl⟩ := index hx
  obtain ⟨j, eq⟩ := index hm
  exact opposite sep eq.symm

theorem count (sep : Separated τ) (M : Ports m w) (mem : ∀ x, τ (M x) ∈ S)
    (cost : S.card ≤ 2*m + b) (d : Bool) (many : n+b ≤ (S ∩ terminals τ d).card) :
    n ≤ (sideEnds M d).card := by
  let g := τ ∘ M
  let T := univ.image g
  have sub : T ⊆ S := image_subset_iff.mpr fun x _ ↦ mem x
  have size : T.card = 2*m := by
    rw [show T = univ.image g from rfl, card_image_of_injective _ ((distinct sep).comp M.injective)]
    simp [Nat.mul_comm]
  have budget : (S \ T).card ≤ b := by
    rw [card_sdiff_of_subset sub]
    omega
  have incl : S ∩ terminals τ d ⊆ (S \ T) ∪ (sideEnds M d).image g := by
    intro y hy
    obtain ⟨h, ht⟩ := mem_inter.mp hy
    by_cases seen : y ∈ T
    · obtain ⟨x, _, rfl⟩ := mem_image.mp seen
      obtain ⟨j, _, eq⟩ := mem_image.mp ht
      have side : (M x).1 = d := congrArg Prod.fst (distinct sep eq.symm)
      exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, side⟩, rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h, seen⟩)
  have bound := (card_le_card incl).trans ((card_union_le _ _).trans
    (add_le_add budget card_image_le))
  omega

end GroupOptimization.GeneralDeltaIP.Flow.MatchExterior
