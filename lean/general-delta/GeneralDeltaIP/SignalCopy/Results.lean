import GeneralDeltaChallenges.SignalCopy
import GeneralDeltaIP.SignalAtoms.Results
import GeneralDeltaIP.SignalCompose.Results

namespace GroupOptimization.GeneralDeltaIP.Signal

open Relations

private theorem overwrite_spec {R : Type} (i j : R) (ne : i ≠ j) (a b : Bits R) :
    ((∀ r, r ≠ i → b r = a r) ∧ b i = b j) ↔ b = a ∘ overwrite i j := by
  constructor
  · rintro ⟨fixed, eq⟩
    funext r
    by_cases same : r = i
    · subst r
      simpa [overwrite] using eq.trans (fixed j ne.symm)
    · simpa [overwrite, same] using fixed r same
  · rintro rfl
    exact ⟨fun r diff ↦ by simp [overwrite, diff], by simp [overwrite, ne.symm]⟩

theorem copy : Copy := by
  rintro R C S T _ _ P o i j ne ⟨c, read⟩
  have changeRow := freeRows P o {i} false (by simp)
  have checkCol := checkCols P o {c} (Set.finite_singleton c)
  constructor
  · have forward := compose P o _ _ _ _ changeRow checkCol
      (fun _ _ _ _ _ _ _ h _ k ↦ h.1.symm.trans k.1)
    refine rewriteRule P o _ _ _ _ forward (by simp) ?_
    intro x z a b
    simp [composite, free, check, read, overwrite_spec i j ne]
  · have backward := compose P o _ _ _ _ checkCol changeRow
      (fun _ _ _ _ _ _ h _ k _ ↦ h.1.trans k.1.symm)
    refine rewriteRule P o _ _ _ _ backward (by simp) ?_
    intro x z a b
    rw [← overwrite_spec i j ne b a]
    simp [composite, free, check, read]
    simp [and_comm, eq_comm]

theorem identity : Identity := by
  intro R C S T _ _ P o
  have same := freeRows P o ∅ false (by simp)
  constructor
  · refine rewriteRule P o _ _ _ _ same id ?_
    intro x z a b
    simp [free, funext_iff]
  · refine rewriteRule P o _ _ _ _ same id ?_
    intro x z a b
    simp [free, funext_iff, eq_comm]

theorem combine : Combine := by
  intro R C S T _ _ P o f g hf hg
  constructor
  · have forward := compose P o _ _ _ _ hf.1 hg.1
      (fun _ _ _ _ _ _ h _ k _ ↦ h.trans k.symm)
    refine rewriteRule P o _ _ _ _ forward (by simp) ?_
    intro x z a b
    simp [composite, Function.comp_assoc]
  · have backward := compose P o _ _ _ _ hg.2 hf.2
      (fun _ _ _ _ _ _ _ h _ k ↦ h.trans k.symm)
    refine rewriteRule P o _ _ _ _ backward (by simp) ?_
    intro x z a b
    simp [composite, Function.comp_assoc]

end GroupOptimization.GeneralDeltaIP.Signal
