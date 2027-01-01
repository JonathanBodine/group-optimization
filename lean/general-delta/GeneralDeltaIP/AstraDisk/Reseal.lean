import GeneralDeltaIP.AstraDisk.Repair

/-! # Recovering a proper drawing with one fewer vertex -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J K T : E → Set Plane} {W P : Set Plane}
    {x y z d : Plane} {S B : Set E} {U V N : Set Sphere} {s : E → Plane}
    {Y : E → Set Plane}

def reseal (a : E → Plane) (x : Plane) (T Y : E → Set Plane) (i : E) :=
  if a i = x then Y i ∪ T i else T i

namespace Repair
variable (h : Repair a b J W P x y U N s T V Y)
include h

lemma same (i : E) (e : a i ≠ x) : reseal a x T Y i = J i := by
  rw [reseal, ite_eq_right e, (h.fixed i e).2.2]

lemma insideOrOld (i : E) : reseal a x T Y i ⊆ shade V ∪ J i := by
  by_cases e : a i = x
  · rw [reseal, ite_eq_left e]
    exact union_subset_union (h.inside i e) (h.sub i)
  rw [h.same i e]
  exact subset_union_right

lemma outside (i : E) : (OnePoint.some '' reseal a x T Y i) \ N =
    (OnePoint.some '' J i) \ N := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z,m,rfl⟩,no⟩
    exact ⟨⟨_,(h.insideOrOld i m).resolve_left (fun u ↦ no (h.subset u)),rfl⟩,no⟩
  rintro _ ⟨⟨z,m,rfl⟩,no⟩
  have r := (h.cover i m).resolve_left (fun u ↦ no (h.subset (h.box u)))
  refine ⟨⟨z,?_,rfl⟩,no⟩
  rw [reseal]
  split
  · exact .inr r
  exact r

lemma offTail (i j : E) (e : a i = x) (ne : i ≠ j) : Y i ∩ T j ⊆ {y} := by
  rintro z ⟨m,k⟩
  rcases h.joint i e ⟨m,.inr (mem_iUnion.mpr ⟨j,k⟩)⟩ with n|n
  · exact n
  exact (ne (h.unique i j e ((mem_singleton_iff.mp n) ▸ h.sub j k))).elim

lemma concat (i : E) (e : a i = x) : Arm y (b i) (Y i ∪ T i) := by
  rw [Arm,image_union]
  apply Arc.concatenate (h.line i e).2 (h.tail i).2 _
    (PTrace.union (h.line i e).1 (h.tail i).1).omit
  rintro _ ⟨z,m,rfl⟩ k
  exact congrArg OnePoint.some (show z = s i from (h.trimMeet i e).le
    ⟨OnePoint.coe_injective.mem_set_image.mp k,h.inside i e m⟩)

lemma drawing : Drawing (moveEnd x y ∘ a) b (reseal a x T Y) (W \ {x}) := by
  have hy : y ∈ W \ {x} := ⟨h.source.right,h.source.ne.symm⟩
  refine ⟨h.source.graph.finite.sdiff,?_,?_,?_⟩
  · intro i
    by_cases e : a i = x
    · rw [comp_apply,moveEnd,ite_eq_left e,reseal,ite_eq_left e]
      exact ⟨PolySet.union (h.line i e).1 (h.tail i).1,h.concat i e⟩
    rw [comp_apply,moveEnd,ite_eq_right e,h.same i e]
    exact h.source.graph.edge i
  · intro i
    by_cases e : a i = x
    · rw [comp_apply,moveEnd,ite_eq_left e,reseal,ite_eq_left e]
      refine Subset.antisymm ?_ (insert_subset ⟨hy,Arm.left (h.concat i e)⟩
        (singleton_subset_iff.mpr ⟨h.source.trimOff i,Arm.right (h.concat i e)⟩))
      rintro w ⟨w',m|m⟩
      · exact .inl (h.oldVertices ⟨h.inside i e m,w'⟩)
      exact .inr ((h.trimHit i e).le ⟨m,w'.1⟩)
    rw [comp_apply,moveEnd,ite_eq_right e,h.same i e]
    refine Subset.antisymm ?_ ?_
    · exact (inter_subset_inter_left _ sdiff_subset).trans (h.source.graph.vertices i).le
    exact insert_subset ⟨⟨h.source.graph.first i,e⟩,Arm.left (h.source.graph.edge i).2⟩
      (singleton_subset_iff.mpr ⟨h.source.trimOff i,Arm.right (h.source.graph.edge i).2⟩)
  intro i j ne z m
  have cases (k) (mem : z ∈ reseal a x T Y k) : (a k = x ∧ z ∈ Y k) ∨ z ∈ T k := by
    rw [reseal] at mem
    split at mem
    · exact mem.imp_left fun hz ↦ ⟨by assumption,hz⟩
    exact .inr mem
  rcases cases i m.1 with ⟨e,k⟩|k <;> rcases cases j m.2 with ⟨f,l⟩|l
  · exact (mem_singleton_iff.mp (h.disjoint i j e f ne ⟨k,l⟩)).symm ▸ hy
  · exact (mem_singleton_iff.mp (h.offTail i j e ne ⟨k,l⟩)).symm ▸ hy
  · exact (mem_singleton_iff.mp (h.offTail j i f ne.symm ⟨l,k⟩)).symm ▸ hy
  exact ⟨h.source.graph.meet i j ne ⟨h.sub i k,h.sub j l⟩,fun eq ↦ h.notX i (eq ▸ k)⟩

end Repair

end GroupOptimization.GeneralDeltaIP.Astra.Disk
