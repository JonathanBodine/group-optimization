import GeneralDeltaIP.AstraApprox.Defect
import GeneralDeltaIP.StarSweep.Results
import GeneralDeltaChallenges.AstraStars

/-! # Four sweeps with no input bound on the defect

Run each sweep for the number of vertices. A failed trial consumes
at least one unit of the split defect. A completed sweep stays put.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision Actual
open scoped Classical


open StarCode Approx

theorem spend {E : Type} [Fintype E]
    (L : Submodule ℚ (E → ℚ)) (W : Submodule (ZMod 2) (E → ZMod 2))
    (Y : Set E) (fail : ¬ clean L W Y) :
    defect (project L Yᶜ) (project W Yᶜ) < defect L W := by
  have bound := splitSection L W Y
  by_contra! le
  apply fail
  unfold defect at bound le
  constructor
  · have h : Nat.log 2 (rho (sectionSpace L Y)) = 0 := by omega
    have small := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (rho (sectionSpace L Y))
    rw [h] at small
    have pos := rho_pos (sectionSpace L Y)
    omega
  apply (distance_eq_zero_iff _ _).mp
  apply Nat.eq_zero_of_le_zero
  exact (distance_le_codimSum ..).trans (by omega)

variable {N m r : ℕ}

theorem sweep_linear (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Finset (Fin m)) :
    let T := sweep H a z B m
    Disjoint T B ∧ T.card ≤ 2 * beta (Cap.rowSpace H) a z ∧ failures H a z B T = ∅ := by
  let L := Cap.rowSpace H
  let W := tension (ZMod 2) a z
  let Y := star a z
  let remaining (T : Finset (Fin m)) :=
    defect (project L (domain Y T)) (project W (domain Y T))
  have inv (j : ℕ) :
      let T := sweep H a z B j
      Disjoint T B ∧ T.card + remaining T ≤ defect L W ∧
        ((failures H a z B T).Nonempty → j ≤ T.card) := by
    induction j with
    | zero =>
      rw [sweep]
      refine ⟨by simp,?_,fun _ ↦ Nat.zero_le _⟩
      rw [card_empty,zero_add]
      exact (Nat.le_add_right _ _).trans (splitDefect L W _)
    | succ j ih =>
      let T := sweep H a z B j
      obtain ⟨dis,size,bound⟩ := ih
      change Disjoint T B at dis
      change T.card + remaining T ≤ defect L W at size
      rw [sweep]
      dsimp only [step]
      by_cases h : (failures H a z B T).Nonempty
      · rw [dite_eq_left h]
        let v := (failures H a z B T).min' h
        have hv : v ∈ failures H a z B T := min'_mem _ h
        obtain ⟨out,fail⟩ := (mem_filter.mp hv).2
        obtain ⟨hb,ht⟩ := not_or.mp (mt mem_union.mpr out)
        refine ⟨Finset.disjoint_insert_left.mpr ⟨hb,dis⟩,?_,fun _ ↦ by rw [card_insert_of_notMem ht]; exact Nat.succ_le_succ (bound h)⟩
        have dirty := mt (pass H a z (domain Y T) v) fail
        obtain ⟨rho_eq,loss_eq⟩ := reindex Y T v L W
        have dec : (fun a b : Fin m ↦ Classical.propDecidable (a = b)) =
            (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
        rw [dec] at rho_eq loss_eq

        have less : remaining (insert v T) < remaining T := by
          have drop := spend (project L (domain Y T)) (project W (domain Y T))
            (localSet Y T v) dirty
          unfold defect at drop
          rw [rho_eq,loss_eq] at drop
          exact drop
        rw [card_insert_of_notMem ht]
        change T.card + 1 + remaining (insert v T) ≤ defect L W
        omega
      rw [dite_eq_right h]
      exact ⟨dis,size,fun bad ↦ (h bad).elim⟩
  let T := sweep H a z B m
  obtain ⟨dis,size,bound⟩ := inv m
  refine ⟨dis,?_,Finset.not_nonempty_iff_eq_empty.mp fun h ↦ ?_⟩
  · have lim : defect L W ≤ 2 * beta L a z := by
      unfold defect beta
      have h := codimSum_le_twice_distance (modTwo L) W
      unfold W at *
      omega
    exact (Nat.le_add_right _ _).trans (size.trans lim)
  obtain ⟨v,hv⟩ := h
  have out := (mem_filter.mp hv).2.1
  have lt : T.card < m := by
    have le := Finset.card_lt_card (show T ⊂ univ from
      ⟨Finset.subset_univ _,fun eq ↦ out (mem_union_right _ (eq (mem_univ v)))⟩)
    simpa using le
  exact lt.not_ge (bound ⟨v,hv⟩)

private theorem mem_removed {V : Type} {h : ℕ} {A : Fin h → Finset V} {v : V} :
    v ∈ removed A ↔ ∃ i, v ∈ A i := by
  simp [removed]

private theorem total_size {V : Type} {h r : ℕ} (A : Fin h → Finset V)
    (small : ∀ i, (A i).card ≤ r) : (removed A).card ≤ h*r := by
  simpa only [removed,card_univ,Fintype.card_fin] using
    card_biUnion_le_card_mul univ A r (fun i _ ↦ small i)

private theorem passes (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m) (h : ℕ) :
    let A := sequence H a z m h
    (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧ (∀ i, (A i).card ≤ 2 * beta (Cap.rowSpace H) a z) ∧
      ∀ i, ∀ v ∉ removed A, StarCode.accepts H (domain (star a z) (A i)) (star a z v) := by
  induction h with
  | zero => exact ⟨fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ h ih =>
    let A := sequence H a z m h
    let T := sweep H a z (removed A) m
    obtain ⟨dis,bound,pass⟩ := sweep_linear H a z (removed A)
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
    change (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧ (∀ i, (C i).card ≤ 2 * beta (Cap.rowSpace H) a z) ∧
      ∀ i, ∀ v ∉ removed C, StarCode.accepts H (domain (star a z) (C i)) (star a z v)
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

theorem charts_linear (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m) (h : ℕ) :
    let A := sequence H a z m h
    Atlas (Cap.rowSpace H) a z A (charts H a z A) (2 * beta (Cap.rowSpace H) a z) := by
  intro A
  obtain ⟨sep,small,good⟩ := passes H a z h
  refine ⟨sep,small,total_size A small,?_,?_⟩
  · intro i v e
    by_cases hv : v ∈ removed A
    · simp [charts,StarCode.row,hv]
    by_cases hit : e ∈ star a z v
    · by_cases pos : positive H (domain (star a z) (A i)) (star a z v) e <;>
        simp [charts,StarCode.row,trial,hv,hit,pos]
    simp [charts,StarCode.row,trial,hv,hit]
  intro i Y
  rw [project,generated,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  by_cases hv : v ∈ removed A
  · simp [charts,StarCode.row,hv]
  simp only [charts,StarCode.row,ite_eq_right hv]
  exact good i v hv



end GroupOptimization.GeneralDeltaIP.Astra.Stars
