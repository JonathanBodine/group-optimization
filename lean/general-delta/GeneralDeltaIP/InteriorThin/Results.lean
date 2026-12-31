import GeneralDeltaChallenges.InteriorDraw
import GeneralDeltaIP.InteriorStars.Basic

/-! # Carrying a thin subgraph through a grid drawing -/

namespace GroupOptimization.GeneralDeltaIP.Interior

open Grid Binary Function Relations Replication

theorem thinInside : ThinInside := by
  rintro E I V _ a z m X ⟨l,t,il,it,edges⟩ ⟨f,hf,thin,rfl⟩
  let r : V → Vertex m := extend t id (fun _ ↦ (0,0))
  have back (u : Vertex m) : r (t u) = u := it.extend_apply id _ u
  refine ⟨l ∘ f,il.comp hf,⟨?_,?_⟩,?_⟩
  · intro i
    change a (l (f i)) ≠ z (l (f i))
    have ne := it.ne (ends_ne (f i))
    rcases edges (f i) with ⟨ha,hz⟩ | ⟨ha,hz⟩
    · rw [ha,hz]
      exact ne
    rw [ha,hz]
    exact ne.symm
  · intro v
    apply le_trans _ (thin.2 (r v))
    refine Set.ncard_le_ncard ?_
    intro i
    change a (l (f i)) = v ∨ z (l (f i)) = v →
      left (f i) = r v ∨ right (f i) = r v
    rcases edges (f i) with ⟨ha,hz⟩ | ⟨ha,hz⟩ <;> rw [ha,hz]
    · exact Or.imp (fun h ↦ (back _).symm.trans (congrArg r h))
        (fun h ↦ (back _).symm.trans (congrArg r h))
    exact fun h ↦ h.symm.imp (fun h ↦ (back _).symm.trans (congrArg r h))
      (fun h ↦ (back _).symm.trans (congrArg r h))
  have read_eq (u : Bits V) :
      Clique.cuts (a ∘ (l ∘ f)) (z ∘ (l ∘ f)) u =
        read (ZMod 2) f (difference m (u ∘ t)) := by
    funext i
    change u (a (l (f i))) + u (z (l (f i))) = difference m (u ∘ t) (f i)
    rw [value]
    rcases edges (f i) with ⟨ha,hz⟩ | ⟨ha,hz⟩
    · rw [ha,hz]
      rfl
    rw [ha,hz,add_comm]
    rfl
  ext x
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    have eq : (u ∘ r) ∘ t = u := funext fun v ↦ congrArg u (back v)
    exact ⟨u ∘ r,by rw [read_eq,eq]⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,⟨u ∘ t,rfl⟩,(read_eq u).symm⟩

end GroupOptimization.GeneralDeltaIP.Interior
