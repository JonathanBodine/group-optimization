import GeneralDeltaIP.GroupExposure.Extend
import GeneralDeltaIP.Trace.Basic

/-! # Exposing the mark space by physical pins

A large minimum cut gives a linking contraction supported away from
both terminals. Extending it maximally isolates the relation on the
prescribed physical positions while retaining large mark rank.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Binary Mark Block Wing

theorem exposure : Exposure := by
  intro E M _ _ T R b faithful bound
  let X : Set (E ⊕ M) := (Sum.inl '' R)ᶜ
  let Q : Set (E ⊕ M) := Set.range Sum.inr
  have qx : Q ⊆ X := by
    rintro _ ⟨a,rfl⟩ ⟨e,_,h⟩
    cases h
  by_contra fail
  have order (S) (qs : Q ⊆ S) (sx : S ⊆ X) : b + 1 ≤ cutOrder T S := by
    by_contra! low
    exact fail ⟨S,qs,Set.disjoint_left.mpr (fun _ h ↦ sx h),Nat.le_of_lt_succ low⟩
  obtain ⟨H,sub,rank,dead⟩ := Exposing.maximal (link T X Q _ qx order)
  let D : Set E := Sum.inl ⁻¹' H
  have dis : Disjoint D R :=
    Set.disjoint_left.mpr fun e he hr ↦ (sub he).1 ⟨e,hr,rfl⟩
  have pins : Sum.inl '' D = H := by
    refine Set.Subset.antisymm (Set.image_preimage_subset _ _) ?_
    rintro (e|a) hit
    · exact ⟨e,hit,rfl⟩
    exact ((sub hit).2 ⟨a,rfl⟩).elim
  have iso : Isolates T D R := by
    intro x hx zero
    rw [pinned,pins,mem_center_iff] at hx
    have mem : x ∈ center T (Xᶜ ∪ H) := by
      apply mem_center_iff.mpr
      refine ⟨hx.1,?_⟩
      rintro i (hi|hi)
      · obtain ⟨e,he,rfl⟩ := not_not.mp hi
        exact zero e he
      exact hx.2 i hi
    apply faithful hx.1 T.zero_mem
    funext e
    by_cases he : e ∈ R
    · exact zero e he
    refine dead x mem (.inl e) ⟨?_,?_⟩
    · rintro ⟨u,hu,eq⟩
      exact he (Sum.inl.inj eq ▸ hu)
    rintro ⟨a,eq⟩
    cases eq
  have upper := bound D dis iso
  rw [attainable,pins] at upper
  rw [rk,show Q = Set.range Sum.inr from rfl,Trace.finrank_project_range] at rank
  exact (Nat.not_succ_le_self b) (rank.trans upper)

end GroupOptimization.GeneralDeltaIP.Relations
