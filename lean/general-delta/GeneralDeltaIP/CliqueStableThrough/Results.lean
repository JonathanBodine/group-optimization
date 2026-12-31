import GeneralDeltaChallenges.CliqueNoThrough
import GeneralDeltaIP.CliqueThroughSlots.Basic

/-! # Stability of zero through gains on smaller regions -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function

variable {E M : Type} {k : ℕ} {A : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R R' Y Y' : Set M} {i : E}

theorem Cleared.mono (clear : Cleared A tag f g R) (sub : R' ⊆ R) :
    Cleared A tag f g R' :=
  ⟨fun i u hu v hv ↦ clear.through i u (sub hu) v (sub hv),
    fun i hit inside ↦ clear.whole i hit (inside.trans sub)⟩

/-- With a contact outside the old region, two surviving contacts exhaust
the portion of the boundary in the old region. -/
private theorem retained_pair [Fintype M] {T : Set M} {u v : M}
    (small : T.ncard ≤ 3) (outside : ¬ T ⊆ R) (sub : R' ⊆ R)
    (hu : u ∈ R') (hv : v ∈ R') (ne : u ≠ v) (tu : u ∈ T) (tv : v ∈ T) :
    T ∩ R ⊆ R' := by
  have lt := Set.ncard_lt_ncard (show T ∩ R ⊂ T from
    ⟨Set.inter_subset_left,fun h ↦ outside (fun _ hx ↦ (h hx).2)⟩)
  have pair : ({u,v} : Set M) ⊆ T ∩ R :=
    Set.insert_subset ⟨tu,sub hu⟩ (Set.singleton_subset_iff.mpr ⟨tv,sub hv⟩)
  have eq := Set.eq_of_subset_of_ncard_le pair (by rw [Set.ncard_pair ne]; omega)
  exact eq.symm.subset.trans (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))

/-- No new equation excludes a word of this folded private space. -/
private theorem include_fold (keep : boundary A tag f i ∩ R ⊆ R') (grow : Y ⊆ Y') :
    privateSpace (fold A f (R ∪ Y)ᶜ) tag i ≤ privateSpace (fold A f (R' ∪ Y')ᶜ) tag i := by
  intro x hx
  refine ⟨⟨hx.1.1,LinearMap.mem_ker.mpr ?_⟩,hx.2⟩
  funext v
  change f x v = 0
  by_contra nz
  have live : v.val ∈ boundary A tag f i := ⟨_,⟨x,ThroughSlots.old hx,rfl⟩,nz⟩
  have out : v.val ∈ (R ∪ Y)ᶜ := by
    rintro (hr | hy)
    · exact v.property (.inl (keep ⟨live,hr⟩))
    exact v.property (.inr (grow hy))
  exact nz (congrFun (LinearMap.mem_ker.mp hx.1.2) ⟨v.val,out⟩)

theorem stableThrough : StableThrough := by
  intro E M _ _ k A tag f g R Y R' Y' small clear sub grow test i u hu v hv ne x elem eq
  obtain ⟨tu,tv⟩ := ThroughSlots.ends elem.1 eq ne
  have hx := ThroughSlots.old elem.1
  by_cases inside : boundary A tag f i ⊆ R
  · exact clear.whole i ⟨u,tu⟩ inside x hx
  have keep := retained_pair (small i) inside sub hu hv ne tu tv
  have dis : Disjoint R (R ∪ Y)ᶜ :=
    Set.disjoint_left.mpr fun _ hr ho ↦ ho (.inl hr)
  exact test i u hu v hv ne x
    ⟨ThroughSlots.keep hx eq dis (sub hu) (sub hv),elem.2.1,
      fun y hy ↦ elem.2.2 y (include_fold keep grow hy)⟩ eq

end GroupOptimization.GeneralDeltaIP.Clique
