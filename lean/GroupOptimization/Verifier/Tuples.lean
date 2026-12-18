import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot

/-!
# Tests over tuples of a fixed length

The tuple length is unrolled before the input dimensions are known.
The base set size is read from the input. Repetitions are permitted
and the empty tuple exists even on an empty base set.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open scoped Classical

universe w

theorem allIndices {Ω : Type w} {E : Env Ω} {n : Ω → ℕ} (k : ℕ)
    (hn : SP E (fun u ↦ .idx (n u)))
    (P : ∀ u, (Fin k → Fin (n u)) → Prop) [∀ u, DecidablePred (P u)]
    (body : ∀ {U : Type w} {j : U → Ω} (D : Env U), Lift D E j →
      ∀ I : ∀ u, Fin k → Fin (n (j u)), SP D (fun u ↦ .indices fun i ↦ (I u i).val) →
      SP D (fun u ↦ .bit (decide (P (j u) (I u))))) :
    SP E (fun u ↦ .bit (decide (∀ f, P u f))) := by
  induction k generalizing Ω with
  | zero =>
    let f : ∀ u, Fin 0 → Fin (n u) := fun _ ↦ Fin.elim0
    have h : SP E (fun u ↦ .indices fun i ↦ (f u i).val) :=
      (zero E).vec fun D _ _ ↦ (arg D).congr fun i ↦ Fin.elim0 i.2
    refine (body E (Lift.refl E) f h).iff fun u ↦ ?_
    exact ⟨fun hp g ↦ Subsingleton.elim (f u) g ▸ hp,fun hp ↦ hp (f u)⟩
  | succ k ih =>
    let R (u : Ω) (i : Fin (n u)) := ∀ f : Fin k → Fin (n u), P u (Fin.cons i f)
    refine (hn.all (R := R) ?_).iff fun u ↦ ?_
    · intro D l hi
      refine (ih (hn.pull l) (fun i f ↦ P i.1 (Fin.cons i.2 f)) ?_).iff fun _ ↦ Iff.rfl
      intro U j B r I hI
      refine body B (r.trans l) (fun i ↦ Fin.cons (j i).2 (I i)) ?_
      refine (hI.prepend (hi.pull r)).congr fun i ↦ ?_
      congr 1
      funext t
      cases t using Fin.cases <;> simp
    refine ⟨fun h f ↦ ?_,fun h i g ↦ h _⟩
    have he : Fin.cons (f 0) (fun t ↦ f t.succ) = f := by
      funext t
      cases t using Fin.cases <;> simp
    exact he ▸ h (f 0) (fun t ↦ f t.succ)

end GroupOptimization.GroupSFM.Machine.Run
