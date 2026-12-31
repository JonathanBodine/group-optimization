import GeneralDeltaChallenges.WallRegionSites

/-! # Covering the occupied sites by a separated set and strand endpoints -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Tracks Wall
open scoped Classical

theorem sites : Sites := by
  intro a m t P S
  ext u
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ((⟨i,⟨e,he,eq⟩,seen⟩|⟨v,⟨l,⟨e,path,he⟩,eq⟩,hv⟩)|⟨v,⟨l,⟨e,path,he⟩,eq⟩,hv⟩)
    · exact ⟨e,he,.inl (.inl ⟨i,⟨e,rfl,eq⟩,seen⟩)⟩
    · exact ⟨e,he,.inl (.inr ⟨v,⟨l,⟨e,path,rfl⟩,eq⟩,hv⟩)⟩
    exact ⟨e,he,.inr ⟨v,⟨l,⟨e,path,rfl⟩,eq⟩,hv⟩⟩
  rintro ⟨e,he,(⟨i,⟨_,rfl,eq⟩,seen⟩|⟨v,⟨l,⟨_,path,rfl⟩,eq⟩,hv⟩)|⟨v,⟨l,⟨_,path,rfl⟩,eq⟩,hv⟩⟩
  · exact .inl (.inl ⟨i,⟨_,he,eq⟩,seen⟩)
  · exact .inl (.inr ⟨v,⟨l,⟨_,path,he⟩,eq⟩,hv⟩)
  exact .inr ⟨v,⟨l,⟨_,path,he⟩,eq⟩,hv⟩

private theorem near_self {r a : ℕ} (u : Site r) : far a u u := by
  simp [far,within,close]

private theorem separated_cover {r : ℕ} (a : ℕ) (S : Set (Site r)) :
    ∃ A ⊆ S, (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ far a u v) ∧
      ∀ u ∈ S, ∃ v ∈ A, far a u v := by
  let family := {A : Set (Site r) | A ⊆ S ∧ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ far a u v}
  obtain ⟨A,⟨sub,sep⟩,best⟩ := Set.exists_max_image family Set.ncard family.toFinite
    ⟨∅,Set.empty_subset _,by simp⟩
  refine ⟨A,sub,sep,?_⟩
  intro u hu
  by_contra! miss
  have out : u ∉ A := fun h ↦ miss u h (near_self _)
  have good : insert u A ∈ family := by
    refine ⟨Set.insert_subset hu sub,?_⟩
    rintro v (rfl|hv) w (rfl|hw) ne
    · exact (ne rfl).elim
    · exact miss _ hw
    · exact fun h ↦ miss _ hv ⟨h.1.symm,h.2.symm⟩
    exact sep v hv w hw ne
  have count := best _ good
  rw [Set.ncard_insert_of_notMem out] at count
  omega

theorem net_of_few (small : Few) : Net := by
  intro a m t P S
  obtain ⟨A,sub,sep,cover⟩ := separated_cover a (P.clear S)
  let B := P.p '' (hi (12*t) '' P.groups S)
  refine ⟨A ∪ P.blocked S ∪ B,?_,?_⟩
  · have loBound : (P.blocked S).ncard ≤ (P.groups S).ncard :=
      le_trans Set.ncard_image_le Set.ncard_image_le
    have hiBound : B.ncard ≤ (P.groups S).ncard :=
      le_trans Set.ncard_image_le Set.ncard_image_le
    have count := small _ _ _ P S A sub sep
    have first := Set.ncard_union_le A (P.blocked S)
    have second := Set.ncard_union_le (A ∪ P.blocked S) B
    omega
  rintro u ((hu|hu)|hu)
  · by_cases close : ∃ v ∈ P.blocked S, far a u v
    · obtain ⟨v,hv,near⟩ := close
      exact ⟨v,.inl (.inr hv),near⟩
    push Not at close
    obtain ⟨v,hv,near⟩ := cover u ⟨hu,close⟩
    exact ⟨v,.inl (.inl hv),near⟩
  · exact ⟨u,.inl (.inr hu),near_self _⟩
  exact ⟨u,.inr hu,near_self _⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
