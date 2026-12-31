import GeneralDeltaIP.CliqueOldCenters.Basic

/-! # Distinct representatives for active old centers -/

namespace GroupOptimization.GeneralDeltaIP.Clique

theorem oldCenters : OldCenters := by
  classical
  intro E M _ _ k l U A W Q tag t f g R O disp dis pieces focus
  let T := boundary A tag f
  let H := sees (fold A f O) t f R
  have each (i : E) : ∃ e, (T i ∩ R).Nontrivial → tag e = i ∧ T i ∩ R ⊆ H (t e) := by
    by_cases active : (T i ∩ R).Nontrivial
    · obtain ⟨e,he,sub⟩ := OldCenters.locate disp dis pieces active
      exact ⟨e,fun _ ↦ ⟨he,sub⟩⟩
    exact ⟨i,fun h ↦ (active h).elim⟩
  choose e spec using each
  let φ (i : E) := if (T i ∩ R).Nontrivial then t (e i) else i
  have active (i) (h : (inners T R i).Nonempty) : (T i ∩ R).Nontrivial := by
    by_contra no
    simp [inners,no] at h
  refine ⟨φ,?_,?_⟩
  · intro i hi j hj eq
    have ai := active i hi
    have aj := active j hj
    have same : t (e i) = t (e j) := by simpa [φ,ai,aj] using eq
    obtain ⟨u,hu⟩ := ai.nonempty
    obtain ⟨v,hv,ne⟩ := aj.exists_ne u
    rw [← (spec i ai).1,← (spec j aj).1]
    exact focus _ _ same u (by rw [(spec i ai).1]; exact hu)
      v (by rw [(spec j aj).1]; exact hv) ne.symm
  intro i hi
  have a := active i hi
  change inners T R i ⊆ H (φ i)
  rw [inners,ite_eq_left a,show φ i = t (e i) from ite_eq_left a]
  exact (spec i a).2

end GroupOptimization.GeneralDeltaIP.Clique
