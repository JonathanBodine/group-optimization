import GeneralDeltaIP.PathCells.Results
import GeneralDeltaIP.PathBlockCover.Results
import GeneralDeltaIP.PathTwigTrim.Results
import GeneralDeltaIP.PathAttach.Results
import GeneralDeltaIP.PathCubeSize.Results

/-! # Projecting the hidden tree to a compatible family of local trials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {L R : Fin k → Fin p} {I : Finset (Fin n)} {g : Fin n → Fin k}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)}
    {b : Fin r → Bool} {x : Fin r → Fin (1+(n+n)) → Bits r}

private theorem marks_mem (h : Draws D P X a c f) (j) : hidden P a c j ∈ X := by
  unfold hidden marks
  refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) j
  · rw [Fin.append_left]
    exact h.shape.root
  rw [Fin.append_right]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) l
  · rw [Fin.append_left]
    split
    · exact h.shape.root
    exact h.start i
  rw [Fin.append_right]
  split
  · exact h.shape.root
  exact h.finish i

private theorem projected (h : Draws D P X a c f) (A : Finset (Fin r)) :
    ∃ Z, Shape univ Z ∧ (∀ j, link Z ((inside D P A).col j)) ∧
      ∀ j, keep A (hidden P a c j) ∈ Z := by
  obtain ⟨Z,hz,sub⟩ := extendAxes (PathCube.project h.shape A (subset_univ _))
  refine ⟨Z,hz,?_,fun j ↦ sub (mem_image_of_mem _ (marks_mem h j))⟩
  intro j
  change link Z (if j ∈ P.inner then keep A (D.col j) else 0)
  split
  · rename_i hj
    rw [← (h.inner j hj).1,keep_sub]
    exact ⟨_,sub (mem_image_of_mem _ (h.start j)),_,sub (mem_image_of_mem _ (h.finish j)),rfl⟩
  exact link_zero ⟨_,hz.root⟩

theorem supply_of (opt : Options) : Supply := by
  rintro r n k p D P ⟨X,a,c,f,h⟩
  obtain ⟨part,dis,_⟩ := cells D P
  choose b ok same using fun i ↦ opt h (cell D P i) (part i)
  refine ⟨b,fun i ↦ keep (cell D P i) ∘ hidden P a c,
    fun i ↦ ⟨ok i,same i,projected h _⟩,?_⟩
  intro i _ j _ ne
  rcases part i with e|hi
  · exact ⟨0,0,fun t ↦ .inl (by simp [e,keep,funext_iff])⟩
  rcases part j with e|hj
  · exact ⟨0,0,fun t ↦ .inr (by simp [e,keep,funext_iff])⟩
  have diff : cell D P i ≠ cell D P j := by
    intro eq
    obtain ⟨u,hu⟩ := (partition D P).2.2.1 _ hi
    exact disjoint_left.mp (dis _ _ ne) hu (eq ▸ hu)
  obtain ⟨u,v,cov⟩ := blockCover h _ hi _ hj diff
  exact ⟨u,v,fun j ↦ cov _ (marks_mem h j)⟩

end GroupOptimization.GeneralDeltaIP.PathPlacement
