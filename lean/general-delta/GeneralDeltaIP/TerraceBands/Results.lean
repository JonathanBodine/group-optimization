import GeneralDeltaChallenges.TerraceBands
import GeneralDeltaIP.TerraceInduced.Results

/-! # Crossing an induced band visits every intermediate level -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open WallGraph Traversal Linkage

theorem intermediate : Intermediate := by
  intro E V a b H U f route A tied x hx xu y hy k lo hi
  by_contra miss
  have below (v) (hv : v ∈ A) (vu : v ∈ U) (le : f v ≤ k) : f v < k :=
    lt_of_le_of_ne le (fun eq ↦ miss ⟨v,⟨vu,eq⟩,hv⟩)
  have all : A ⊆ {v | f v < k} := by
    apply tied.closed _ hx (below x hx xu lo)
    rintro u _ (lt : f u < k) v hv ⟨e,he,edge⟩
    have ends := route.live e he
    have step := route.step e he
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact below _ hv ends.2 (step.2.trans lt)
    · exact below _ hv ends.1 (step.1.trans lt)
  exact hi.not_gt (all hy)

theorem bands : Bands := by
  intro E V a b H U f l i j route rows pos _ last B
  have good (k) (hk : k ∈ Set.Icc i j) :=
    rows k (pos.trans_le hk.1) (hk.2.trans_lt last)
  refine ⟨slice U f '' Set.Icc i j, ⟨?_,?_,?_⟩,?_⟩
  · rintro _ ⟨k,_,rfl⟩ _ ⟨r,_,rfl⟩ ne
    exact Set.disjoint_left.mpr fun _ h g ↦ ne (congrArg (slice U f) (h.2.symm.trans g.2))
  · rintro _ ⟨k,hk,rfl⟩
    apply (restricted a b B _).mpr
    refine lift a b H _ _ ?_ (good k hk).2
    rintro x ⟨xu,eq⟩
    exact ⟨xu,eq.symm ▸ hk⟩
  · rintro S ⟨whole,⟨x,⟨xu,hx⟩,xs⟩,⟨y,⟨_,hy⟩,ys⟩⟩ _ ⟨k,hk,rfl⟩
    have tied := ((restricted a b B S).mp whole).more (show B ⊆ H from fun _ h ↦ h.1)
    exact intermediate a b H U f route S tied x xs xu y ys k
      (hx.trans_le hk.1) (hk.2.trans_eq hy.symm)
  · have inj : Set.InjOn (slice U f) (Set.Icc i j) := by
      intro k hk r _ eq
      obtain ⟨x,hx⟩ := (good k hk).1
      have hr : x ∈ slice U f r := eq ▸ hx
      exact hx.2.symm.trans hr.2
    rw [inj.ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]

end GroupOptimization.GeneralDeltaIP.Terrace
