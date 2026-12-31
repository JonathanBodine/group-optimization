import GeneralDeltaChallenges.TerraceDock
import GeneralDeltaIP.WallGraphTravel.Results

/-! # Stopping disjoint paths at their first model contacts -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open WallGraph Traversal Function

theorem first : First := by
  rintro E V a b H A B i tied hi ⟨v,hb,ha⟩
  obtain ⟨n,f,walk,start,finish,sub⟩ := travel a b H A tied i hi v ha
  let hits := f ⁻¹' B
  have live : hits.Nonempty := ⟨Fin.last n,show f (Fin.last n) ∈ B by rwa [finish]⟩
  obtain ⟨j,hit,least⟩ := Set.exists_min_image hits id hits.toFinite live
  refine ⟨f '' Set.Icc 0 j,(Set.image_subset_range _ _).trans sub,
    traceWalk a b H n f walk 0 j (Fin.zero_le _),
    ⟨0,⟨le_rfl,Fin.zero_le _⟩,start⟩,f j,?_⟩
  ext x
  constructor
  · rintro ⟨⟨k,hk,rfl⟩,mem⟩
    exact congrArg f (le_antisymm hk.2 (least k mem))
  · rintro rfl
    exact ⟨⟨j,⟨Fin.zero_le _,le_rfl⟩,rfl⟩,hit⟩

theorem extend : Extend := by
  intro E V F X J a b H l r R s T model dis hits only
  let R' (j : X) := R j ∪ {v | ∃ i, s i = j ∧ v ∈ T i}
  have old (j) : R j ⊆ R' j := Set.subset_union_left
  have added (i) : T i ⊆ R' (s i) := fun v hv ↦ .inr ⟨i,rfl,hv⟩
  refine ⟨R',⟨fun j ↦ (model.live j).mono (old j),?_,?_,?_⟩,old,added⟩
  · rintro i j v (hi | ⟨k,rfl,hk⟩) (hj | ⟨m,rfl,hm⟩)
    · exact model.apart i j v hi hj
    · exact (only m i ⟨v,hi,hm⟩).symm
    · exact only k j ⟨v,hj,hk⟩
    · exact congrArg s (by_contra fun ne ↦ Set.disjoint_left.mp (dis ne) hk hm)
  · intro j w step
    obtain ⟨x,hx⟩ := model.live j
    have base : ∀ y ∈ R j, w x = w y :=
      model.tied j w (fun u hu v hv ↦ step u (old j hu) v (old j hv)) x hx
    have same : ∀ y ∈ R' j, w x = w y := by
      rintro y (hy | ⟨i,rfl,hy⟩)
      · exact base y hy
      obtain ⟨path,z,hz,inside⟩ := hits i
      exact (base z hz).trans (path w
        (fun u hu v hv ↦ step u (added i hu) v (added i hv)) z inside y hy)
    exact fun u hu v hv ↦ (same u hu).symm.trans (same v hv)
  · intro e
    obtain ⟨u,hu,v,hv,adj⟩ := model.crosses e
    exact ⟨u,old _ hu,v,old _ hv,adj⟩

theorem dock : Dock := by
  intro E V F X J I a b H l r R g t p T model roots dis paths touch
  have piece (j : J) : ∃ S ⊆ T j, Tied a b H S ∧ p j ∈ S ∧
      ∃ i, S ∩ Set.range t = {t i} := by
    obtain ⟨path,hp,meet⟩ := paths j
    obtain ⟨S,sub,tied,mem,x,eq⟩ := first a b H _ _ _ path hp meet
    have hx : x ∈ S ∩ Set.range t := eq.symm ▸ Set.mem_singleton _
    obtain ⟨i,rfl⟩ := hx.2
    exact ⟨S,sub,tied,mem,i,eq⟩
  choose S sub tied mem s eq using piece
  have endpt (j) : t (s j) ∈ S j :=
    (show t (s j) ∈ S j ∩ Set.range t by rw [eq]; exact Set.mem_singleton _).1
  have apart : Pairwise (fun i j ↦ Disjoint (S i) (S j)) :=
    fun i j ne ↦ (dis ne).mono (sub i) (sub j)
  have inj : Injective s := by
    intro i j same
    by_contra ne
    exact Set.disjoint_left.mp (apart ne) (endpt i) (same.symm ▸ endpt j)
  have only (i j) (meet : meets (R j) (S i)) : (g ∘ s) i = j := by
    obtain ⟨x,hx,hi⟩ := meet
    have ht := touch i ⟨sub i hi,Set.mem_iUnion.mpr ⟨j,hx⟩⟩
    have hx' : x ∈ S i ∩ Set.range t := ⟨hi,ht⟩
    rw [eq,Set.mem_singleton_iff] at hx'
    exact model.apart _ _ x (hx'.symm ▸ roots (s i)) hx
  obtain ⟨R',new,old,added⟩ := extend a b H l r R (g ∘ s) S model apart
    (fun i ↦ ⟨tied i,t (s i),roots _,endpt i⟩) only
  exact ⟨s,R',inj,new,old,fun j ↦ added j (mem j)⟩

end GroupOptimization.GeneralDeltaIP.Terrace
