import GeneralDeltaChallenges.ForestMachine
import GeneralDeltaIP.ForestSearch.Results
import GeneralDeltaIP.ForestTraversal.Results
import GeneralDeltaIP.ForestParentCode.Results

/-! # Computing the common sector and all its forest data -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

private theorem barrier_eq {m : ℕ} (A : Fin 4 → Finset (Fin m)) :
    A 0 ∪ A 1 ∪ A 2 = barrier A := by
  ext v
  simp only [barrier,StarRepair.removed,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    exact ⟨2,h⟩
  rintro ⟨i,h⟩
  fin_cases i
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  exact Or.inr h

private theorem edgeCode {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {U : ∀ i, Finset (Fin (m i))}
    (src : SP E (fun i ↦ pack (H i) (a i) (z i))) (mask : SP E (fun i ↦ .mask (U i))) :
    SP E (fun i ↦ .mask (edgeSet (a i) (z i) ↑(U i)).toFinset) := by
  have ends := src.snd.snd
  refine ends.fst.len.mask fun _ l e ↦ ?_
  have p := (ends.fst.pull l).get (i := fun i ↦ i.2) e
  have q := (ends.snd.pull l).get (i := fun i ↦ i.2) e
  have hit := ((mask.pull l).mem p).disj ((mask.pull l).mem q)
  refine ((p.eqFin q).neg.conj hit).iff fun i ↦ ?_
  rw [Set.mem_toFinset]
  rfl

theorem sectorCode : SectorCode := by
  intro Ω E N m r _ H a z A src masks disj
  have avoid : SP E (fun i ↦ .mask (barrier (A i))) :=
    (unionCode (unionCode (masks 0) (masks 1)) (masks 2)).congr fun i ↦
      congrArg Value.mask (barrier_eq _)
  let U := fun i ↦ ball (a i) (z i) (barrier (A i)) (A i 3) (m i)
  have seen : SP E (fun i ↦ .mask (U i)) := ballCode src avoid (masks 3) src.fst
  choose T real bound good using fun i ↦ buildSector (a i) (z i) (A i) (disj i)
  have up : SP E (fun i ↦ Path.labels (T i).up) :=
    (parentCode src avoid (masks 3)).congr fun i ↦ by rw [(real i).1]
  have ht : SP E (fun i ↦ Value.indices (T i).ht) :=
    (layerCode src avoid (masks 3)).congr fun i ↦ by rw [(real i).2.1]
  have active (i : Ω) (v : Fin (m i)) : v ∈ (T i).P v ↔ (T i).up v ≠ v := by
    rw [(real i).1]
    exact (real i).2.2.1 v
  have paths := pathsCode (T := T) (fun i ↦ (good i).valid) active bound up
  refine ⟨T,fun i ↦ edgeSet (a i) (z i) ↑(U i),⟨up,ht,paths,?_⟩,edgeCode src seen,good⟩
  refine src.fst.mask fun _ l v ↦ ?_
  have next := (up.pull l).get (i := fun i ↦ i.2) v
  refine (next.eqFin v).neg.iff fun i ↦ ?_
  rw [Set.mem_toFinset]
  exact (active _ _).symm

end GroupOptimization.GeneralDeltaIP.ForestCode
