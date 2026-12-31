import GeneralDeltaChallenges.CliqueThrough
import GeneralDeltaIP.CliqueArmLists.Systems

/-! # Private words after imposing the outside equations -/

namespace GroupOptimization.GeneralDeltaIP.Clique.ThroughSlots

open Relations Function

variable {E M : Type} {k : ℕ} {A : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {O R T : Set M} {i : E} {r u v : M} {β : Fin k} {w : Bits M} {x : Bits E}

def Solution (X : Space E) (S : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (T : Set M) (r : M) (w : Bits M) (β : Fin k) :=
  ∃ h J slot, Slots X S f g T r h J slot ∧ ∀ v ∈ T, v ≠ r → h v β = w r + w v

theorem old (hx : x ∈ privateSpace (fold A f O) tag i) : x ∈ privateSpace A tag i :=
  ⟨hx.1.1,hx.2⟩

theorem keep (hx : x ∈ privateSpace A tag i) (eq : f x = pair u v)
    (dis : Disjoint R O) (hu : u ∈ R) (hv : v ∈ R) :
    x ∈ privateSpace (fold A f O) tag i := by
  refine ⟨⟨hx.1,LinearMap.mem_ker.mpr ?_⟩,hx.2⟩
  funext j
  change f x j = 0
  rw [eq]
  by_contra nz
  have inside : j.val ∈ R := by
    rcases mem_pair.mp (show j.val ∈ support (pair u v) from nz) with h|h
    · exact h.1.symm ▸ hu
    · exact h.1.symm ▸ hv
  exact Set.disjoint_left.mp dis inside j.property

theorem ends (hx : x ∈ privateSpace (fold A f O) tag i) (eq : f x = pair u v)
    (ne : u ≠ v) : u ∈ boundary A tag f i ∧ v ∈ boundary A tag f i :=
  ⟨⟨_,⟨x,old hx,eq⟩,mem_pair.mpr (.inl ⟨rfl,ne⟩)⟩,
    ⟨_,⟨x,old hx,eq⟩,mem_pair.mpr (.inr ⟨rfl,ne⟩)⟩⟩

/-- Leave one coordinate of an elementary word available. The other
coordinates support no nonzero word of the folded private space. -/
theorem single (elem : Pair.Elementary (privateSpace (fold A f O) tag i) x)
    (eq : f x = pair r v) (hit : v ∈ T) (only : ∀ u ∈ T, u ≠ r → u = v)
    (val : g x β = w r + w v) :
    Solution (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g T r w β := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp elem.2.1
  have live : e ∈ support x := he
  let J := support x \ {e}
  have sub : support x ⊆ tag ⁻¹' {i} := (Pair.mem_onSet.mp elem.1).2
  refine ⟨fun _ ↦ g x,J,fun _ ↦ e,⟨Set.sdiff_subset.trans sub,fun _ ↦ ⟨v,hit⟩,?_,?_⟩,?_⟩
  · intro y hy small
    by_contra nz
    have back := elem.2.2 _ hy nz (small.trans Set.sdiff_subset)
    exact (small (back live)).2 rfl
  · intro u hu ne
    rw [only u hu ne]
    refine ⟨sub live,fun h ↦ h.2 rfl,x,elem.1,?_,?_,eq,rfl⟩
    · intro j hj
      by_cases je : j = e
      · exact .inl je
      exact .inr ⟨hj,je⟩
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ he
  intro u hu ne
  rw [only u hu ne]
  exact val

end GroupOptimization.GeneralDeltaIP.Clique.ThroughSlots
