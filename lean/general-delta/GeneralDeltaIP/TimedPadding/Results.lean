import GeneralDeltaChallenges.TimedPadding

/-! # Preserving validity on a common finite border alphabet -/

namespace GroupOptimization.GeneralDeltaIP.Timed

open Border Function Finset

theorem preserve : Preserve := by
  intro R C S T E F A B u v good entry out feed I J _ _ p q hp hq obstruction
  obtain ⟨ne,card,detect,silent⟩ := obstruction
  have same : (pick B p q).entry = (pick A p q).entry := by simp [pick,entry]
  apply good p q hp hq
  refine ⟨ne,card,same ▸ detect,?_⟩
  intro t
  obtain ⟨x,hx,hzero⟩ := silent (v t)
  refine ⟨x,?_,?_⟩
  · rw [← same,hx]
    exact funext fun j ↦ feed (q j) t
  · funext s
    simpa only [evaluate, pick, comp_apply, out, Pi.zero_apply] using congrFun hzero (u s)

theorem pad : Pad := by
  intro S T _ _ h d t B hs ht path good
  obtain ⟨u⟩ : Nonempty (S ↪ Fin h) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hs)
  obtain ⟨v⟩ : Nonempty (T ↪ Fin h) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using ht)
  let D : Band (Fin (d+1)) (Fin d) (Fin h) (Fin h) :=
    ⟨⟨B.middle.entry, fun i ↦ extend u (B.middle.out i) 0,
        fun j ↦ extend v (B.middle.feed j) 0⟩, B.upper, B.lower⟩
  exact ⟨D,path,preserve (tile B t) (tile D t) u v good rfl
    (fun i ↦ u.injective.extend_apply (B.middle.out i.2) 0)
    (fun j ↦ v.injective.extend_apply (B.middle.feed j.2) 0)⟩

private theorem finite_band (R C S T : Type) [Fintype R] [Fintype C] [Fintype S] [Fintype T] :
    Finite (Band R C S T) := by
  apply Finite.of_injective (fun B : Band R C S T ↦
    (B.middle.entry, B.middle.out, B.middle.feed, B.upper, B.lower))
  rintro ⟨⟨_,_,_⟩,_,_⟩ ⟨⟨_,_,_⟩,_,_⟩
  simp [and_assoc]

theorem chooseBand : ChooseBand := by
  classical
  intro h d validAt
  let B := Band (Fin (d+1)) (Fin d) (Fin h) (Fin h)
  let _ : Finite B := finite_band _ _ _ _
  let _ : Fintype {b : B // Jump.path b} := Fintype.ofFinite _
  by_contra fail
  have bounded (b : {b : B // Jump.path b}) : ∃ k, ∀ t ≥ k, ¬valid (tile b.val t) := by
    have bad : ¬enough b.val := fun good ↦ fail ⟨b.val,b.property,good⟩
    unfold enough at bad
    push Not at bad
    exact bad
  choose k hk using bounded
  obtain ⟨b,path,good⟩ := validAt (univ.sup k)
  exact hk ⟨b,path⟩ _ (le_sup (f := k) (mem_univ _)) good

end GroupOptimization.GeneralDeltaIP.Timed
