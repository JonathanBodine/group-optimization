import GeneralDeltaChallenges.StarSweep

/-! # Signed charts from successive sweeps -/

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Binary Saturation StarRepair Subdivision
open scoped Classical

private theorem mem_removed {V : Type} {h : ℕ} {A : Fin h → Finset V} {v : V} :
    v ∈ removed A ↔ ∃ i, v ∈ A i := by
  simp [removed]

private theorem total_size {V : Type} {h r : ℕ} (A : Fin h → Finset V)
    (small : ∀ i, (A i).card ≤ r) : (removed A).card ≤ h*r := by
  simpa only [removed,card_univ,Fintype.card_fin] using
    card_biUnion_le_card_mul univ A r (fun i _ ↦ small i)

private theorem passes (hs : Sweep) {N m r D k : ℕ}
    (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (cap : Cap.rho (Cap.rowSpace H) ≤ D)
    (close : distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k) (h : ℕ) :
    let A := sequence H a z (D * budget D k) h
    (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧ (∀ i, (A i).card ≤ D * budget D k) ∧
      ∀ i, ∀ v ∉ removed A, accepts H (domain (star a z) (A i)) (star a z v) := by
  induction h with
  | zero => exact ⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ h ih =>
    let A := sequence H a z (D * budget D k) h
    let T := sweep H a z (removed A) (D * budget D k)
    obtain ⟨dis,bound,pass⟩ := hs H a z cap close (removed A)
    let C : Fin (h+1) → Finset (Fin m) := Fin.cons T A
    have head : C 0 = T := Fin.cons_zero ..
    have tail (i : Fin h) : C i.succ = A i := Fin.cons_succ ..
    have sep (i : Fin h) : Disjoint T (A i) :=
      dis.mono_right (fun v hv ↦ mem_removed.mpr ⟨i,hv⟩)
    have sub : removed A ∪ T ⊆ removed C := by
      intro v hv
      apply mem_removed.mpr
      rcases mem_union.mp hv with old | fresh
      · obtain ⟨i,hi⟩ := mem_removed.mp old
        exact ⟨i.succ,by rwa [tail]⟩
      exact ⟨0,by rwa [head]⟩
    change (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧ (∀ i, (C i).card ≤ D * budget D k) ∧
      ∀ i, ∀ v ∉ removed C, accepts H (domain (star a z) (C i)) (star a z v)
    refine ⟨?_,?_,?_⟩
    · intro i j ne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (ne rfl).elim
        | succ j => rw [head,tail]; exact sep j
      | succ i =>
        cases j using Fin.cases with
        | zero => rw [head,tail]; exact (sep i).symm
        | succ j =>
          rw [tail,tail]
          exact ih.1 (fun eq ↦ ne (congrArg Fin.succ eq))
    · intro i
      cases i using Fin.cases with
      | zero => rw [head]; exact bound
      | succ j => rw [tail]; exact ih.2.1 j
    intro i v hv
    have out : v ∉ removed A ∪ T := fun h ↦ hv (sub h)
    cases i using Fin.cases with
    | zero =>
      rw [head]
      by_contra ne
      have bad : v ∈ failures H a z (removed A) T := mem_filter.mpr ⟨mem_univ _,out,ne⟩
      change failures H a z (removed A) T = ∅ at pass
      rw [pass] at bad
      exact (notMem_empty v) bad
    | succ j =>
      rw [tail]
      exact ih.2.2 j v (fun h ↦ out (mem_union.mpr (Or.inl h)))

theorem charts_of (hs : Sweep) : Charts := by
  intro N m r D k H a z cap close h A
  obtain ⟨sep,small,good⟩ := passes hs H a z cap close h
  refine ⟨sep,small,total_size A small,?_,?_⟩
  · intro i v e
    by_cases hv : v ∈ removed A
    · simp [charts,row,hv]
    by_cases hit : e ∈ star a z v
    · by_cases pos : positive H (domain (star a z) (A i)) (star a z v) e <;>
        simp [charts,row,trial,hv,hit,pos]
    simp [charts,row,trial,hv,hit]
  intro i Y
  rw [project,generated,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  by_cases hv : v ∈ removed A
  · simp [charts,row,hv]
  simp only [charts,row,ite_eq_right hv]
  exact good i v hv

end GroupOptimization.GeneralDeltaIP.StarCode
