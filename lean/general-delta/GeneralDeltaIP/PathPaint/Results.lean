import GeneralDeltaChallenges.PathOptions
import GeneralDeltaIP.PathMarks.Results
import GeneralDeltaIP.PathCubeReal.Results
import GeneralDeltaIP.PathBlocks.Results

/-! # Assembling a path matrix from accepted cell trials -/

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix PathCube
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)} {P : Plan n k p}

private theorem rooted_projection {X : Finset (Bits r)} (tree : Shape univ X)
    (A : Finset (Fin r)) {o : Bits r} (ho : o ∈ X) :
    ∃ Y, Shape A Y ∧ (∀ m ∈ X, keep A m - keep A o ∈ Y) ∧
      ∀ v, link X v → link Y (keep A v) := by
  let W := X.image (keep A)
  let Y := W.image (fun u ↦ u - keep A o)
  have h : Shape A W := PathCube.project tree A (subset_univ _)
  have shifted {v} (l : link W v) : link Y v := by
    obtain ⟨a,ha,c,hc,e⟩ := l
    exact ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hc,by rw [sub_sub_sub_cancel_right,e]⟩
  have mem (m) (hm : m ∈ X) : keep A m - keep A o ∈ Y :=
    mem_image_of_mem _ (mem_image_of_mem _ hm)
  refine ⟨Y,⟨?_,?_,fun i hi ↦ shifted (h.steps i hi),card_image_le.trans h.size⟩,mem,
    fun _ hv ↦ shifted (link_project hv A)⟩
  · simpa only [sub_self] using mem o ho
  intro w hw i hi
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  simp [h.bounds u hu i hi,keep,hi]

private theorem checked_segments {A : Finset (Fin r)} {z u : Fin (1+(n+n)) → Bits r}
    (allowed : check D P A z) (agree : PathSlots.agrees (groups P) z u)
    (j l : Fin n) (same : P.same j l) :
    segment u j - segment u l = keep A (D.col j - D.col l) := by
  have s : groups P (start j) = groups P (start l) := by
    simp only [groups,marks,start,Fin.append_right,Fin.append_left,
      ite_eq_right same.1,ite_eq_right same.2.1,same.2.2]
  have f : groups P (finish j) = groups P (finish l) := by
    simp only [groups,marks,finish,Fin.append_right,ite_eq_right same.1,
      ite_eq_right same.2.1,same.2.2]
  rw [← allowed j l same]
  unfold segment
  rw [sub_sub_sub_comm,agree _ _ f,agree _ _ s,sub_sub_sub_comm]

theorem assemble_of (cells : Cells) : Assemble := by
  intro r n k p D P b x accepted
  let C := cell D P
  let y := fun i m ↦ keep (C i) (x i m) - keep (C i) (x i 0)
  have localData (i : Fin r) : ∃ Y, Shape (C i) Y ∧ (∀ m, y i m ∈ Y) ∧
      ∀ j ∈ P.inner, supported (C i) (D.col j) → link Y (D.col j) := by
    obtain ⟨X,sh,links,marks⟩ := (accepted.1 i).2.2
    obtain ⟨Y,shY,mem,keepLink⟩ := rooted_projection sh (C i) (marks 0)
    refine ⟨Y,shY,fun m ↦ mem _ (marks m),fun j hj sup ↦ ?_⟩
    have l := links j
    change link X (if j ∈ P.inner then keep (C i) (D.col j) else 0) at l
    rw [ite_eq_left hj,keep_self sup] at l
    simpa only [keep_self sup] using keepLink _ l
  choose Y shape member inner using localData
  have compatible : PathMarks.compatible univ y := by
    intro i hi j hj ne
    obtain ⟨a,c,ac⟩ := accepted.2 i hi j hj ne
    exact ⟨keep (C i) a - keep (C i) (x i 0),keep (C j) c - keep (C j) (x j 0),
      fun m ↦ (ac m).imp (fun h ↦ by simp only [y,h]) (fun h ↦ by simp only [y,h])⟩
  obtain ⟨_,dis,whole,each,total⟩ := cells D P
  obtain ⟨Z,shapeZ,links,positions⟩ := PathMarks.join_ok univ C Y y 0
    (fun i _ j _ ↦ dis i j) (fun i _ ↦ shape i) (fun i _ ↦ member i)
    (fun _ _ ↦ sub_self _) compatible
  rw [show univ.biUnion C = univ from whole] at shapeZ
  have inn (j) (hj : j ∈ P.inner) : (paint D P x).col j = D.col j := by
    change (if j ∈ P.inner then D.col j else ∑ i, keep (C i) (segment (x i) j)) = _
    rw [ite_eq_left hj]
  have out (j) (hj : j ∉ P.inner) :
      (paint D P x).col j = ∑ i, keep (C i) (segment (x i) j) := by
    change (if j ∈ P.inner then D.col j else ∑ i, keep (C i) (segment (x i) j)) = _
    rw [ite_eq_right hj]
  refine ⟨(PathCube.realization _).mpr ⟨Z,shapeZ,?_⟩,inn,?_⟩
  · intro j
    by_cases hj : j ∈ P.inner
    · rw [inn j hj]
      obtain ⟨_,_,_,_,_,linked⟩ := partition D P
      rcases linked j hj with eq | ⟨A,hA,sup⟩
      · rw [eq]
        exact link_zero ⟨_,shapeZ.root⟩
      obtain ⟨i,rfl⟩ := each A hA
      exact links i (mem_univ _) _ (inner i j hj sup)
    rw [out j hj]
    refine ⟨_,positions (start j),_,positions (finish j),?_⟩
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by simp only [y,sub_sub_sub_cancel_right,segment,keep_sub]
  intro j l same
  rw [out j same.1,out l same.2.1,← sum_sub_distrib]
  refine (sum_congr rfl ?_).trans (total _)
  intro i _
  have chk : check D P (C i) (shifts D P (C i) (b i)) := (accepted.1 i).1
  rw [← keep_sub,checked_segments chk (accepted.1 i).2.1 j l same]
  exact keep_twice (Subset.refl _) _

end GroupOptimization.GeneralDeltaIP.PathPlacement
