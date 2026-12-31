import GeneralDeltaChallenges.WallGraphPaths

/-! # A common centre for up to three prescribed vertices -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Function
open scoped Classical

theorem fork_of_travel (path : Travel) (sub : Trace) : Fork := by
  intro M V a b X S p tied mem
  obtain ⟨n,f,wf,left,right,fs⟩ := path a b X S tied _ (mem 0) _ (mem 1)
  obtain ⟨m,g,wg,third,last,gs⟩ := path a b X S tied _ (mem 2) _ (mem 0)
  -- Stop the second walk at its first contact with the first walk.
  let hits := g ⁻¹' Set.range f
  have live : hits.Nonempty := ⟨Fin.last m,0,left.trans last.symm⟩
  obtain ⟨j,hit,first⟩ := Set.exists_min_image hits id hits.toFinite live
  obtain ⟨i,same⟩ := hit
  let A := f '' Set.Icc 0 i
  let B := f '' Set.Icc i (Fin.last n)
  let C := g '' Set.Icc 0 j
  have meet (v : V) (ha : v ∈ A) (hb : v ∈ B) : v = f i := by
    obtain ⟨k,hk,rfl⟩ := ha
    obtain ⟨l,hl,eq⟩ := hb
    obtain rfl := wf.1 eq
    exact congrArg f (le_antisymm hk.2 hl.1)
  have joined (v : V) (hc : v ∈ C) (hv : v ∈ Set.range f) : v = f i := by
    obtain ⟨k,hk,rfl⟩ := hc
    have eq : k = j := le_antisymm hk.2 (first k hv)
    exact (congrArg g eq).trans same.symm
  refine ⟨f i,![A,B,C],fs (Set.mem_range_self i),?_,?_⟩
  · intro k
    fin_cases k
    · exact ⟨(Set.image_subset_range _ _).trans fs,
        ⟨i,⟨Fin.zero_le _,le_rfl⟩,rfl⟩,⟨0,⟨le_rfl,Fin.zero_le _⟩,left⟩,
        sub a b X n f wf 0 i (Fin.zero_le _)⟩
    · exact ⟨(Set.image_subset_range _ _).trans fs,
        ⟨i,⟨le_rfl,Fin.le_last _⟩,rfl⟩,⟨Fin.last n,⟨Fin.le_last _,le_rfl⟩,right⟩,
        sub a b X n f wf i _ (Fin.le_last _)⟩
    exact ⟨(Set.image_subset_range _ _).trans gs,
      ⟨j,⟨Fin.zero_le _,le_rfl⟩,same.symm⟩,⟨0,⟨le_rfl,Fin.zero_le _⟩,third⟩,
      sub a b X m g wg 0 j (Fin.zero_le _)⟩
  intro k l ne v hv hw
  fin_cases k <;> fin_cases l <;> try exact (ne rfl).elim
  · exact meet v hv hw
  · exact joined v hw (Set.image_subset_range _ _ hv)
  · exact meet v hw hv
  · exact joined v hw (Set.image_subset_range _ _ hv)
  · exact joined v hv (Set.image_subset_range _ _ hw)
  exact joined v hv (Set.image_subset_range _ _ hw)

theorem arms_of_fork (triple : Fork) : Arms := by
  intro M V E _ a b X S p tied live mem size
  obtain ⟨e⟩ : Nonempty (E ↪ Fin 3) := by
    apply Embedding.nonempty_of_card_le
    rwa [Fintype.card_fin,← Nat.card_eq_fintype_card]
  let q : Fin 3 → S := extend e (fun i ↦ ⟨p i,mem i⟩) (fun _ ↦ ⟨_,live.choose_spec⟩)
  have eq (i : E) : (q (e i)).val = p i := by
    unfold q
    rw [e.injective.extend_apply]
  obtain ⟨o,A,base,each,meet⟩ := triple a b X S (fun j ↦ (q j).val) tied (fun j ↦ (q j).property)
  refine ⟨o,A ∘ e,base,?_,fun i j ne ↦ meet _ _ (e.injective.ne ne)⟩
  intro i
  obtain ⟨sub,center,hit,connected⟩ := each (e i)
  exact ⟨sub,center,(eq i) ▸ hit,connected⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
