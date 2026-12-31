import GeneralDeltaIP.CliqueRestoreTerminals.Basic

/-! # Restoring all terminal labels after repairing a sample -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Replication Function
open scoped Classical

theorem restoreTerminals : RestoreTerminals := by
  intro E M _ _ H a p sampled pairs complete
  choose j rep using RestoreTerminals.represent sampled pairs complete
  let r : M → M := fun i ↦ (p (j i)).val
  refine ⟨r,le_antisymm ?_ ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have image : sample E a x ∈ copies ⊤ p := by
      rw [← sampled.1]
      exact ⟨x,hx,rfl⟩
    obtain ⟨v,_,eq⟩ := image
    refine ⟨extend Subtype.val v 0,Submodule.mem_top,funext fun i ↦ ?_⟩
    change extend Subtype.val v 0 (p (j i)).val = x (.inr i)
    rw [Subtype.val_injective.extend_apply,rep i x hx]
    exact congrFun eq (j i)
  · rintro _ ⟨v,_,rfl⟩
    obtain ⟨x,hx,eq⟩ := RestoreTerminals.lift sampled (v ∘ Subtype.val)
    exact ⟨x,hx,funext fun i ↦ (rep i x hx).trans (congrFun eq (j i))⟩
  intro w elem
  obtain ⟨u,v,readPair⟩ := pairs w elem
  exact ⟨u.val,v.val,readPair⟩

end GroupOptimization.GeneralDeltaIP.Clique
