import GeneralDeltaChallenges.MarkStop
import GeneralDeltaIP.MarkTransfer.Assign
import GeneralDeltaIP.MarkThin.Results

/-! # Assigning the retained positions to a shore of a clean cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark.Stopping

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

open Majorities

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {X Q H : Set ι} {e : C → Fin 3 → ι}

theorem either (s : Sums B Q Set.univ) (T : Set ι) :
    Knows B T Q ∨ Knows B Tᶜ Q := by
  by_contra bad
  unfold Knows at bad
  push Not at bad
  obtain ⟨⟨x,hx,left,i,hi,ni⟩,⟨y,hy,right,j,hj,nj⟩⟩ := bad
  have yi := right i (fun h ↦ ni (left i h))
  have xj := left j (by by_contra h; exact nj (right j h))
  obtain ⟨k,_,eq⟩ := s i hi j hj ⟨x,hx,fun h ↦ ni (h.trans xj)⟩
  have xk : x k ≠ 0 := by rwa [eq x hx,xj,add_zero]
  have yk := right k (fun h ↦ xk (left k h))
  rw [eq y hy,yi,zero_add] at yk
  exact nj yk

theorem sums_project {R : Set ι} (s : Sums B Q R) :
    Sums (project B R) (Subtype.val ⁻¹' Q) Set.univ := by
  rintro i hi j hj ⟨_,⟨x,hx,rfl⟩,ne⟩
  obtain ⟨k,hk,eq⟩ := s i hi j hj ⟨x,hx,ne⟩
  refine ⟨⟨k,hk⟩,Set.mem_univ _,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact eq y hy

def Fits (U : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (A S : Set ι) : Prop :=
  Knows U Sᶜ A ∧ ∀ c j, e c j ∈ S → e c j ∉ A

theorem select [Fintype C] {r : C → Fin 3 → ↥(Q ∪ Xᶜ)}
    (tag : ∀ c j, (r c j).val = e c j) (h : Movable B e X Q H)
    (S : Set ↥(Q ∪ Xᶜ)) (clean : Clean r univ S) :
    let W := project (center B H) (Q ∪ Xᶜ)
    Fits W r (Subtype.val ⁻¹' Q) S ∨ Fits W r (Subtype.val ⁻¹' Q) Sᶜ := by
  intro W
  rcases h with ⟨c,hq⟩ | ⟨bare,sums⟩
  · have eq (x : ↥(Q ∪ Xᶜ)) (hx : x.val ∈ Q) : x ∈ S ↔ votes (r c) S := by
      obtain ⟨j,hj⟩ := hq hx
      have ex : x = r c j := Subtype.ext (hj.symm.trans (tag c j).symm)
      rw [ex]
      exact clean c (mem_univ _) j
    by_cases m : votes (r c) S
    · right
      rw [Fits,compl_compl]
      exact ⟨fun _ _ z x hx ↦ z x ((eq x hx).mpr m),
        fun _ _ out hx ↦ out ((eq _ hx).mpr m)⟩
    exact .inl ⟨fun _ _ z x hx ↦ z x (fun a ↦ m ((eq x hx).mp a)),
      fun _ _ inside hx ↦ m ((eq _ hx).mp inside)⟩
  have none (c) (j) : (r c j).val ∉ Q := by rw [tag]; exact bare c j
  rcases either (sums_project sums) S with a | b
  · right
    rw [Fits,compl_compl]
    exact ⟨a,fun c j _ ↦ none c j⟩
  exact .inl ⟨b,fun c j _ ↦ none c j⟩

end GroupOptimization.GeneralDeltaIP.Mark.Stopping
