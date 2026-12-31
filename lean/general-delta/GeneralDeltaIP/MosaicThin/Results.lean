import GeneralDeltaChallenges.MosaicExpand
import GeneralDeltaIP.GridRead.Results

/-! # Selecting one representative of each label in distinct cells -/

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Function Grid Block Replication
open scoped Classical

private theorem fresh {I C : Type} [Fintype I] {b d : ℕ} {tag : I × Fin d → C}
    (small : ∀ c, (fiber tag c).ncard ≤ b) (many : Fintype.card I * b < d)
    (a : I → Fin d) (i : I) : ∃ k, ∀ j, tag (i,k) ≠ tag (j,a j) := by
  let bad (j : I) := (fiber tag (tag (j,a j))).toFinset
  have bound (j : I) (_ : j ∈ univ) : (bad j).card ≤ b := by
    rw [← Set.ncard_coe_finset]
    simpa [bad] using small (tag (j,a j))
  by_contra! all
  have sub : (univ : Finset (Fin d)).image (Prod.mk i) ⊆ univ.biUnion bad := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,eq⟩ := all k
    exact mem_biUnion.mpr ⟨j,mem_univ _,Set.mem_toFinset.mpr eq⟩
  have le := (card_le_card sub).trans (card_biUnion_le_card_mul _ bad b bound)
  rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    card_univ,Fintype.card_fin,card_univ] at le
  exact many.not_ge le

theorem spread : Spread := by
  intro I C _ b d tag small many
  suffices pick : ∀ S : Set I, ∃ a : I → Fin d, Set.InjOn (fun i ↦ tag (i,a i)) S by
    obtain ⟨a,inj⟩ := pick Set.univ
    exact ⟨a,fun _ _ eq ↦ inj (Set.mem_univ _) (Set.mem_univ _) eq⟩
  intro S
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨fun _ ↦ ⟨0,(Nat.zero_le _).trans_lt many⟩,Set.injOn_empty _⟩
  | @insert i S out _ ih =>
    obtain ⟨a,inj⟩ := ih
    obtain ⟨k,unused⟩ := fresh small many a i
    have unchanged (j) (hj : j ∈ S) : update a i k j = a j :=
      update_of_ne (fun eq : j = i ↦ out (eq ▸ hj)) _ _
    refine ⟨update a i k,?_⟩
    rintro x (rfl|hx) y (rfl|hy) eq <;> dsimp only at eq
    · rfl
    · rw [update_self,unchanged _ hy] at eq
      exact (unused _ eq).elim
    · rw [update_self,unchanged _ hx] at eq
      exact (unused _ eq.symm).elim
    rw [unchanged _ hx,unchanged _ hy] at eq
    exact inj hx hy eq

theorem thinMarks : ThinMarks := by
  intro E I C _ _ U X p b d minor cells many
  obtain ⟨P,l,inj,off,read⟩ := (readMinor _ _).mp minor
  have small (c : C) : (fiber (p ∘ l) c).ncard ≤ b :=
    (Set.ncard_le_ncard_of_injOn l (fun _ h ↦ h) inj.injOn).trans (cells c)
  obtain ⟨a,separate⟩ := spread b d (p ∘ l) small many
  let select := fun i ↦ (i,a i)
  refine ⟨P,l ∘ select,separate,fun i ↦ off _,?_⟩
  have eq : pinRead U P (l ∘ select) = copies (pinRead U P l) select :=
    (copies_comp _ l select).symm
  rw [eq,read,expansion]
  exact copies_leftInverse X (fun _ ↦ rfl)

end GroupOptimization.GeneralDeltaIP.Mosaic
