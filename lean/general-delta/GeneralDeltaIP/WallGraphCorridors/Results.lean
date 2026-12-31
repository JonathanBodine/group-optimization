import GeneralDeltaChallenges.WallGraphMap

/-! # Joining local fans into corridors for a subcubic model -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open scoped Classical

private theorem across {M V : Type} {a b : M → V} {X : Set M}
    {S T : Set V} {u v : V} (hs : Tied a b X S) (ht : Tied a b X T)
    (hu : u ∈ S) (hv : v ∈ T) (adj : Adj a b X u v) : Tied a b X (S ∪ T) := by
  intro w step
  have left := hs w fun i hi j hj ↦ step i (.inl hi) j (.inl hj)
  have right := ht w fun i hi j hj ↦ step i (.inr hi) j (.inr hj)
  have bridge := step u (.inl hu) v (.inr hv) adj
  have same : ∀ i ∈ S ∪ T, w i = w v := by
    rintro i (hi|hi)
    · exact (left i hi u hu).trans bridge
    exact right i hi v hv
  exact fun i hi j hj ↦ (same i hi).trans (same j hj).symm

theorem corridors_of_arms (arms : Arms) : Corridors := by
  intro M V E H _ a b X l r R thin model
  choose u hu v hv edge using model.crosses
  let I (h : H) := {i | l i = h ∨ r i = h}
  let p (h : H) (i : I h) := if l i.val = h then u i.val else v i.val
  have inside (h : H) (i : I h) : p h i ∈ R h := by
    obtain ⟨i,hi⟩ := i
    change (if l i = h then u i else v i) ∈ R h
    split
    · next eq => rw [← eq]; exact hu _
    next ne => exact (hi.resolve_left ne) ▸ hv i
  have degree (h : H) : Nat.card ↥(I h) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact thin.2 h
  choose o A fan using fun h ↦
    arms a b X (R h) (p h) (model.tied h) (model.live h) (inside h) (degree h)
  let C (i : E) := A (l i) ⟨i,.inl rfl⟩ ∪ A (r i) ⟨i,.inr rfl⟩
  have part (i : E) (x : V) (hx : x ∈ C i) :
      ∃ h, ∃ hi : i ∈ I h, x ∈ A h ⟨i,hi⟩ := by
    rcases hx with left|right
    · exact ⟨l i,.inl rfl,left⟩
    exact ⟨r i,.inr rfl,right⟩
  refine ⟨o,C,?_,?_,?_,?_⟩
  · intro h k eq
    exact model.apart h k (o h) (fan h).1 (eq.symm ▸ (fan k).1)
  · intro i
    obtain ⟨_,ol,ul,tl⟩ := (fan (l i)).2.1 ⟨i,.inl rfl⟩
    obtain ⟨_,orr,vr,tr⟩ := (fan (r i)).2.1 ⟨i,.inr rfl⟩
    refine ⟨.inl ol,.inr orr,across tl tr ?_ ?_ (edge i)⟩
    · simpa [p] using ul
    simpa [p,thin.1 i] using vr
  · intro i h hit
    obtain ⟨k,hk,mem⟩ := part i (o h) hit
    have eq := model.apart k h (o h) (((fan k).2.1 ⟨i,hk⟩).1 mem) (fan h).1
    subst k
    exact hk
  intro i j ne x xi xj
  obtain ⟨h,hi,first⟩ := part i x xi
  obtain ⟨k,hj,second⟩ := part j x xj
  have eq := model.apart h k x (((fan h).2.1 ⟨i,hi⟩).1 first) (((fan k).2.1 ⟨j,hj⟩).1 second)
  subst k
  exact ⟨h,((fan h).2.2 ⟨i,hi⟩ ⟨j,hj⟩
    (fun e ↦ ne (congrArg Subtype.val e)) x first second).symm⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
