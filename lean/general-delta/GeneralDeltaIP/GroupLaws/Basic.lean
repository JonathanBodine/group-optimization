import GeneralDeltaChallenges.RelationGroups
import GeneralDeltaIP.WingCost.Basic

/-! # Sections on unchanged labels and sums over mark groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

open Wing

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x : Bits (E ⊕ M)} {z : Bits M}

theorem Section.le {U S : Space I} (h : Section U S) : S ≤ U := by
  obtain ⟨_,rfl⟩ := h
  exact inf_le_left

theorem Section.trans {U S R : Space I} (h : Section U S) (j : Section S R) :
    Section U R := by
  obtain ⟨A,rfl⟩ := h
  obtain ⟨B,rfl⟩ := j
  refine ⟨A ∪ B,?_⟩
  ext w
  simp only [mem_center_iff,Set.forall_mem_union,and_assoc]

theorem Section.pin {U S : Space I} (h : Section U S) (A : Set I) :
    Section U (center S A) := h.trans ⟨A,rfl⟩

theorem Section.of_support {U S : Space I} (h : Section U S) {w : Bits I} (hw : w ∈ U)
    (sub : support w ⊆ live S) : w ∈ S := by
  obtain ⟨A,rfl⟩ := h
  refine mem_center_iff.mpr ⟨hw,fun i hi ↦ by_contra fun ne ↦ ?_⟩
  obtain ⟨y,hy,ny⟩ := sub (show i ∈ support w from ne)
  exact ny ((mem_center_iff.mp hy).2 _ hi)

theorem mem_restricted {D : Set M} :
    x ∈ restricted L D ↔ x ∈ L ∧ support (marks E M x) ⊆ D := by
  rw [restricted,mem_center_iff]
  refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ by_contra fun n ↦ hj (h _ ⟨j,n,rfl⟩),?_⟩
  rintro sub _ ⟨j,n,rfl⟩
  exact by_contra fun ne ↦ n (@sub j ne)

theorem Reps.inj (h : Reps L g f) : Injective f := h.2.injective

variable [Fintype M]

theorem collapse_apply (g : M → I) (z : Bits M) (i : I) :
    collapse g z i = ∑ a ∈ (fiber g i).toFinset, z a := rfl

theorem collapse_single (g : M → I) (a : M) (t : ZMod 2) :
    collapse g (Pi.single a t) = Pi.single (g a) t := by
  ext i
  rw [collapse_apply]
  by_cases h : g a = i
  · subst i
    rw [Finset.sum_eq_single_of_mem a (Set.mem_toFinset.mpr rfl)]
    · simp
    exact fun b _ ne ↦ Pi.single_eq_of_ne ne _
  rw [Pi.single_eq_of_ne (Ne.symm h)]
  exact sum_eq_zero fun b hb ↦ Pi.single_eq_of_ne (fun eq : b = a ↦
    h (eq ▸ (show g b = i from Set.mem_toFinset.mp hb))) _

theorem collapse_pair (g : M → I) (a b : M) :
    collapse g (pair a b) = pair (g a) (g b) := by
  rw [pair,map_add,collapse_single,collapse_single,pair]

theorem collapse_wt (g : M → I) (z : Bits M) : wt (collapse g z) ≤ wt z := by
  have sub : support (collapse g z) ⊆ g '' support z := by
    intro i hi
    by_contra hn
    apply hi
    rw [collapse_apply]
    refine sum_eq_zero fun a ha ↦ ?_
    exact by_contra fun ne ↦ hn ⟨a,ne,Set.mem_toFinset.mp ha⟩
  exact (Set.ncard_le_ncard sub).trans Set.ncard_image_le

variable [Fintype I]

theorem Grouped.le (grp : Grouped T L s r g C) : L ≤ T := grp.sectioned.le

theorem Grouped.mark (grp : Grouped T L s r g C) (hx : x ∈ L) :
    support (marks E M x) ⊆ active L := ((grp.range _).mp ⟨x,hx,rfl⟩).1

theorem Grouped.code (grp : Grouped T L s r g C) (hx : x ∈ L) : codeMap E g x ∈ C :=
  ((grp.range _).mp ⟨x,hx,rfl⟩).2

theorem Grouped.lift (grp : Grouped T L s r g C) (sub : support z ⊆ active L) (hz : collapse g z ∈ C) :
    ∃ x ∈ L, marks E M x = z := (grp.range z).mpr ⟨sub,hz⟩

end GroupOptimization.GeneralDeltaIP.Relations
