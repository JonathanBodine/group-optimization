import GeneralDeltaChallenges.PathMarks
import GeneralDeltaIP.PathAttach.Results

namespace GroupOptimization.GeneralDeltaIP.PathMarks

open Finset PathCube
open scoped Classical

theorem join_of (endBlock : Leaf) : Join := by
  intro ι M _ r J B X x o
  induction J using Finset.strongInductionOn with
  | _ J ih =>
  intro dis shape marks root compat
  rcases J.eq_empty_or_nonempty with rfl | ne
  · refine ⟨{0},⟨by simp,?_,?_,by simp⟩,by simp,by simp⟩
    · intro v hv
      rw [mem_singleton.mp hv]
      exact fun _ _ ↦ rfl
    · simp [axes]
  obtain ⟨i,hi,last⟩ := endBlock J x ne compat o
  let K := J.erase i
  have sub : K ⊆ J := erase_subset i J
  obtain ⟨Z,tree,links,positions⟩ := ih K (erase_ssubset hi)
    (fun a ha b hb ↦ dis a (sub ha) b (sub hb))
    (fun a ha ↦ shape a (sub ha)) (fun a ha ↦ marks a (sub ha))
    (fun a ha ↦ root a (sub ha)) (fun a ha b hb ↦ compat a (sub ha) b (sub hb))
  have apart : Disjoint (K.biUnion B) (B i) := by
    refine disjoint_left.mpr fun a ha ↦ ?_
    obtain ⟨j,hj,mem⟩ := mem_biUnion.mp ha
    exact disjoint_left.mp (dis j (sub hj) i hi (mem_erase.mp hj).1) mem
  have site : ∃ u ∈ Z, ∀ m ∈ off o (x i), (∑ j ∈ K, x j m) = u := by
    by_cases live : (off o (x i)).Nonempty
    · obtain ⟨m,hm⟩ := live
      refine ⟨_,positions m,fun t ht ↦ sum_congr rfl fun j hj ↦ ?_⟩
      exact last j (sub hj) (mem_erase.mp hj).1 t ht m hm
    exact ⟨0,tree.root,fun m hm ↦ (live ⟨m,hm⟩).elim⟩
  obtain ⟨u,hu,agree⟩ := site
  obtain ⟨whole,keep⟩ := attach_ok tree (shape i hi) apart u hu
  refine ⟨PathCube.attach Z (X i) u,?_,?_,?_⟩
  · rw [union_comm,← biUnion_insert,show insert i K = J from insert_erase hi] at whole
    exact whole
  · intro j hj v hv
    by_cases eq : j = i
    · subst j
      exact keep v (.inr hv)
    exact keep v (.inl (links j (mem_erase.mpr ⟨eq,hj⟩) v hv))
  · intro m
    rw [← add_sum_erase J (fun j ↦ x j m) hi]
    by_cases hm : m ∈ off o (x i)
    · exact mem_union_right _ (mem_image.mpr ⟨x i m,marks i hi m,by rw [agree m hm]⟩)
    have same : x i m = x i o := by
      by_contra h
      apply hm
      simp [off,h]
    rw [same,root i hi,zero_add]
    exact mem_union_left _ (positions m)

end GroupOptimization.GeneralDeltaIP.PathMarks
