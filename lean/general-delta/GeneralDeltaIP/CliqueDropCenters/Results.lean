import GeneralDeltaChallenges.CliqueBranches
import GeneralDeltaIP.SignedIntact.Results

/-! # Isolating deleted centers and locating ordinary vertices -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Signed
open scoped Classical

namespace Centers

variable {M C : Type} {T : C → Set M} {X S : Set (M ⊕ C)}
    {Y : Set M} {x y : M ⊕ C} {w : Cost (M ⊕ C)} {a : ZMod 2} {d : ℕ}

def labels (T : C → Set M) : M ⊕ C → Set M
  | .inl x => {x}
  | .inr i => T i

theorem cover [Fintype M] [Fintype C] (small : ∀ i, (T i).ncard ≤ 3)
    (X : Set (M ⊕ C)) : ∃ Y, Y.ncard ≤ 3 * X.ncard ∧ ∀ x ∈ X, labels T x ⊆ Y := by
  let F := fun x ↦ (labels T x).toFinset
  refine ⟨↑(X.toFinset.biUnion F),?_,?_⟩
  · rw [Set.ncard_coe_finset,Set.ncard_eq_toFinset_card',mul_comm]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ X.toFinset, 3 := by
        apply sum_le_sum
        intro x _
        rw [show (F x).card = (labels T x).ncard from (Set.ncard_eq_toFinset_card' _).symm]
        cases x with
        | inl => simp [labels]
        | inr i => exact small i
      _ = _ := by simp
  · intro x hx z hz
    exact mem_biUnion.mpr ⟨x,Set.mem_toFinset.mpr hx,Set.mem_toFinset.mpr hz⟩

/-- Every surviving edge has both endpoints outside the original deletion. -/
theorem avoids (cover : ∀ x ∈ X, labels T x ⊆ Y)
    (edge : (stars T).adj x y a) (hx : x ∈ retained Y) (hy : y ∈ retained Y) :
    y ∈ Xᶜ := by
  intro hit
  cases y with
  | inl z => exact hy ⟨z,cover _ hit (Set.mem_singleton _),rfl⟩
  | inr i =>
    cases x with
    | inl z => exact hx ⟨z,cover _ hit edge.1,rfl⟩
    | inr => exact False.elim edge

theorem outside (cover : ∀ x ∈ X, labels T x ⊆ Y) (path : Trip (stars T) w x y a S d)
    (start : x ∈ Xᶜ) (keep : S ⊆ retained Y) : S ⊆ Xᶜ := by
  induction path with
  | nil => exact Set.singleton_subset_iff.mpr start
  | step edge _ tail ih =>
    obtain ⟨hx,rest⟩ := Set.insert_subset_iff.mp keep
    exact Set.insert_subset start (ih (avoids cover edge hx (rest tail.left)) rest)

theorem same (none : ¬ ∃ x, Sum.inl x ∈ S)
    (path : Trip (stars T) w x y a X d) (sub : X ⊆ S) : x = y := by
  cases path with
  | nil => rfl
  | @step x z _ _ _ _ _ adj _ tail =>
    exfalso
    cases x with
    | inl u => exact none ⟨u,sub (Set.mem_insert _ _)⟩
    | inr i =>
      cases z with
      | inl v => exact none ⟨v,sub (Set.mem_insert_of_mem _ tail.left)⟩
      | inr => exact False.elim adj

end Centers

theorem dropCenters : DropCenters := by
  intro M C _ _ T X B small sub closed
  obtain ⟨Y,size,cover⟩ := Centers.cover small X
  refine ⟨Y,size,?_⟩
  intro x hx y hy a S path keep
  exact Set.subset_inter (closed x hx.1 y hy.1 a S path
    (Centers.outside cover path (sub hx.1) keep)) keep

theorem touchesOrdinary : TouchesOrdinary := by
  intro M C _ _ n T L small big full i
  by_contra none
  obtain ⟨x|c,hx⟩ := full.1 i
  · exact none ⟨x,hx⟩
  let D : Set (M ⊕ C) := Sum.inl '' T c
  have cover : ({i}ᶜ : Set (Fin n)) ⊆ {j | ¬ Disjoint (L j) D} := by
    intro j hj
    obtain ⟨_,u,hu,v,hv,edge⟩ := full.2.2.2 i j (Ne.symm (show j ≠ i from hj))
    obtain ⟨_,_,sub,path⟩ := full.2.2.1 i _ hx _ hu
    obtain rfl := Centers.same none path sub
    cases v with
    | inl z => exact Set.not_disjoint_iff.mpr ⟨_,hv,z,edge.1,rfl⟩
    | inr => exact False.elim edge
  have bound := (Set.ncard_le_ncard cover).trans ((touched L full.2.1 D).trans
    ((show D.ncard ≤ (T c).ncard from Set.ncard_image_le).trans (small c)))
  rw [Set.ncard_compl,Set.ncard_singleton,Nat.card_fin] at bound
  omega

end GroupOptimization.GeneralDeltaIP.Clique
