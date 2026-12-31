import GeneralDeltaChallenges.ProfileBasis
import GeneralDeltaIP.RowProfiles.Results

/-! # Minimal covers by principal upsets -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

variable {V : Type} [DecidableEq V] {R : Finset (Finset V)} {A S U : Finset V}
  {v x y : V}

theorem mem_profile : x ∈ profile R v ↔ x ∈ sky R ∧ higher R v x ∧ higher R x v :=
  mem_filter

theorem profile_subset : profile R v ⊆ sky R := filter_subset _ _

theorem self_mem_profile (hv : v ∈ sky R) : v ∈ profile R v :=
  mem_profile.mpr ⟨hv, higher.refl _ _, higher.refl _ _⟩

theorem Up.profile_subset (h : Up R S) (hv : v ∈ S) : profile R v ⊆ S :=
  fun x hx ↦ h.2 v hv x (mem_profile.mp hx).2.1

theorem profile_eq (h : higher R x y) (k : higher R y x) : profile R x = profile R y := by
  ext z
  rw [mem_profile, mem_profile]
  exact ⟨fun ⟨hz, p, q⟩ ↦ ⟨hz, k.trans p, q.trans h⟩,
    fun ⟨hz, p, q⟩ ↦ ⟨hz, h.trans p, q.trans k⟩⟩

theorem profile_disjoint (h : ¬ higher R x y) : Disjoint (profile R x) (profile R y) := by
  refine disjoint_left.mpr fun _ hx hy ↦ ?_
  exact h ((mem_profile.mp hx).2.1.trans (mem_profile.mp hy).2.2)

theorem profile_disjoint_of_ne (h : profile R x ≠ profile R y) :
    Disjoint (profile R x) (profile R y) := by
  by_cases p : higher R x y
  · exact (profile_disjoint (fun q ↦ h (profile_eq p q))).symm
  exact profile_disjoint p

/-- A marked profile meets an upset precisely when its representative belongs to it. -/
theorem Up.subset_remove_iff (hu : Up R U) (hs : U ⊆ S) (A : Finset V) :
    U ⊆ S \ A.biUnion (profile R) ↔ Disjoint A U := by
  constructor
  · intro h
    exact disjoint_left.mpr fun x hx hu' ↦ (mem_sdiff.mp (h hu')).2
      (mem_biUnion.mpr ⟨x, hx, self_mem_profile (hu.1 hu')⟩)
  intro hd x hx
  refine mem_sdiff.mpr ⟨hs hx, fun h ↦ ?_⟩
  obtain ⟨v, hv, hvx⟩ := mem_biUnion.mp h
  exact disjoint_left.mp hd hv (hu.2 x hx v (mem_profile.mp hvx).2.2)

theorem Up.remove_profiles (hs : Up R S)
    (hm : ∀ j ∈ A, ∀ x ∈ S, higher R x j → higher R j x) :
    Up R (S \ A.biUnion (profile R)) := by
  refine ⟨sdiff_subset.trans hs.1, fun x hx y p ↦ ?_⟩
  obtain ⟨hxs, hxa⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hs.2 x hxs y p, fun hy ↦ ?_⟩
  obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hy
  have q := p.trans (mem_profile.mp hyj).2.2
  exact hxa (mem_biUnion.mpr ⟨j, hj, mem_profile.mpr ⟨hs.1 hxs, hm j hj x hxs q, q⟩⟩)

theorem profileBasis : ProfileBasis := by
  intro V _ R S hs
  let C := S.powerset.filter fun (J : Finset V) ↦ ∀ x ∈ S, ∃ j ∈ J, higher R j x
  have hS : S ∈ C := mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl, fun x hx ↦ ⟨x, hx, higher.refl _ _⟩⟩
  obtain ⟨J, hJ, least⟩ := C.exists_min_image card ⟨S, hS⟩
  obtain ⟨hsub, cover⟩ := mem_filter.mp hJ
  have sub := mem_powerset.mp hsub
  have sep : ∀ j ∈ J, ∀ k ∈ J, higher R j k → j = k := by
    intro j hj k hk p
    by_contra hne
    apply (card_erase_lt_of_mem hk).not_ge
    apply least
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), ?_⟩
    intro x hx
    obtain ⟨y, hy, q⟩ := cover x hx
    by_cases e : y = k
    · subst y
      exact ⟨j, mem_erase.mpr ⟨hne, hj⟩, p.trans q⟩
    exact ⟨y, mem_erase.mpr ⟨e, hy⟩, q⟩
  have low : ∀ j ∈ J, ∀ x ∈ S, higher R x j → higher R j x := by
    intro j hj x hx p
    obtain ⟨k, hk, q⟩ := cover x hx
    rwa [← sep k hk j hj (q.trans p)]
  refine ⟨J, sub, cover, sep, low, ?_, ?_⟩
  · intro U hu hsub A ha
    exact ⟨hs.remove_profiles (fun j hj ↦ low j (ha hj)), hu.subset_remove_iff hsub A⟩
  intro U hu
  refine ⟨fun h ↦ sub.trans h, fun h x hx ↦ ?_⟩
  obtain ⟨j, hj, p⟩ := cover x hx
  exact hu.2 j (h hj) x p

end GroupOptimization.GeneralDeltaIP.PolyHit
