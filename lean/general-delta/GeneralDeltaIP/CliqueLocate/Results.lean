import GeneralDeltaIP.CliqueLocate.Labels

/-! # Extending pins until the clique determines every word

Any nonzero word invisible on the specified clique permits an additional
pin on its support. Subtracting a multiple of that word imposes the new
pin without changing any clique reading.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Block Replication Function Relations Wing

namespace Location

variable {E : Type} {U : Space E} {n : ℕ} {q : Edge n → E} {P : Set E}

theorem extend (spec : Specified U q P) {x : Bits E} (hx : x ∈ center U P)
    (hide : ∀ e, x (q e) = 0) {i : E} (nz : x i ≠ 0) : Specified U q (insert i P) := by
  obtain ⟨inj,dis,eq⟩ := spec
  refine ⟨inj,Set.disjoint_left.mpr ?_,?_⟩
  · rintro _ ⟨e,rfl⟩ (rfl | hit)
    · exact nz (hide e)
    exact Set.disjoint_left.mp dis ⟨e,rfl⟩ hit
  rw [← eq]
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨mem,pin⟩ := mem_center_iff.mp hz
    exact mem_copies.mpr ⟨z,mem_center_iff.mpr ⟨mem,fun _ h ↦ pin _ (.inr h)⟩,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  let y := z - (z i / x i) • x
  have hy : y ∈ center U P := (center U P).sub_mem hz ((center U P).smul_mem _ hx)
  obtain ⟨mem,pin⟩ := mem_center_iff.mp hy
  refine mem_copies.mpr ⟨y,mem_center_iff.mpr ⟨mem,?_⟩,?_⟩
  · rintro j (rfl | hj)
    · simp [y,div_mul_cancel₀ _ nz]
    exact pin j hj
  funext e
  simp [y,hide]

end Location

theorem completePins : CompletePins := by
  intro E _ U n q P spec
  obtain ⟨H,⟨sub,valid⟩,big⟩ := Set.exists_max_image
    {H | P ⊆ H ∧ Specified U q H} Set.ncard (Set.toFinite _) ⟨P,Set.Subset.rfl,spec⟩
  refine ⟨H,sub,valid,?_⟩
  intro x hx hide
  funext i
  by_contra nz
  have out : i ∉ H := fun h ↦ nz ((mem_center_iff.mp hx).2 i h)
  have le := big (insert i H) ⟨sub.trans (Set.subset_insert ..),Location.extend valid hx hide nz⟩
  rw [Set.ncard_insert_of_notMem out] at le
  omega

end GroupOptimization.GeneralDeltaIP.Clique
