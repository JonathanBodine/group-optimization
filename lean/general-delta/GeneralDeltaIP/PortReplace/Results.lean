import GeneralDeltaChallenges.PortReplace
import GeneralDeltaIP.PortExchange.Results
import GeneralDeltaIP.PortVolumes.Results

/-! # Substitution against arbitrary exterior columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

theorem exchange : Exchange := exchangeOf permitted

theorem permits.mono {ι : Type} {S T : Set (ι → ℚ)} {x : ι → ℚ} (h : permits S x)
    (le : S ⊆ T) : permits T x :=
  h.imp id fun h ↦ h.imp (fun hx ↦ le hx) fun hx ↦ le hx

theorem useProfile : UseProfile := by
  intro ι _ _ W u v P S
  ext d
  constructor
  · rintro ⟨ne,M,cols,eq⟩
    have nz : M.det ≠ 0 := by simpa [← eq] using ne
    obtain ⟨A,hA⟩ := P.available
    rw [← eq]
    by_cases two : ∃ i j, i ≠ j ∧ M.col i ∈ Set.range (trio u v) ∧ M.col j ∈ Set.range (trio u v)
    · exact ⟨A,hA,exchange u v M (P.pair _ hA) nz cols two⟩
    by_cases any : ∃ i, M.col i ∈ Set.range (trio u v)
    · obtain ⟨i,z,hz⟩ := any
      obtain ⟨B,hB,h⟩ := P.each z
      refine ⟨B,hB,permitted nz fun j ↦ ?_⟩
      by_cases e : i = j
      · rw [← e,← hz]
        exact h.mono Set.subset_union_left
      exact .inr (.inl (.inr ((cols j).resolve_left fun g ↦ two ⟨i,j,e,⟨z,hz⟩,g⟩)))
    exact ⟨A,hA,permitted nz fun j ↦
      .inr (.inl (.inr ((cols j).resolve_left fun g ↦ any ⟨j,g⟩)))⟩
  rintro ⟨D,hD,h⟩
  apply of_permits _ h
  intro x hx
  rcases hx with a|a
  · exact (P.subset D hD x a).mono Set.subset_union_left
  exact .inr (.inl (.inr a))

private theorem trio_map {ι ι' : Type} (u v : ι → ℚ) (f : (ι → ℚ) →ₗ[ℚ] (ι' → ℚ))
    (i : Fin 3) : f (trio u v i) = trio (f u) (f v) i := by
  fin_cases i <;> simp [trio]

private theorem push {ι ι' : Type} {D : Set (ι → ℚ)} (f : (ι → ℚ) →ₗ[ℚ] (ι' → ℚ))
    {x : ι → ℚ} (h : permits D x) : permits (f '' D) (f x) := by
  rcases h with rfl|h|h
  · exact .inl (map_zero _)
  · exact .inr (.inl ⟨_,h,rfl⟩)
  exact .inr (.inr ⟨_,h,map_neg _ _⟩)

theorem mapProfile : MapProfile := by
  intro ι ι' W u v P f
  refine ⟨P.available.image _,?_,?_,?_⟩
  · rintro _ ⟨D,hD,rfl⟩ _ ⟨x,hx,rfl⟩
    apply (push f (P.subset _ hD _ hx)).mono
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(trio_map ..).symm⟩
  · intro i
    obtain ⟨D,hD,h⟩ := P.each i
    exact ⟨_,⟨D,hD,rfl⟩,by rw [← trio_map]; exact push _ h⟩
  rintro _ ⟨D,hD,rfl⟩
  obtain ⟨i,j,ne,a,b⟩ := P.pair D hD
  exact ⟨i,j,ne,by rw [← trio_map]; exact push _ a,by rw [← trio_map]; exact push _ b⟩

theorem profileOf (a : ResidualSubset) (b : ResidualEach) (c : ResidualPair) :
    ChannelsProfile := by
  intro E _ p t A B u v f g h
  obtain ⟨D,m,_⟩ := b h 0
  exact ⟨⟨D,m⟩,a h,b h,c h⟩

end GroupOptimization.GeneralDeltaIP.PortMinor
