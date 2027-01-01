import GeneralDeltaChallenges.AstraDiskPatch
import GeneralDeltaIP.PortCutLocal.Results

/-! # Tracking summands through an edit restricted to exceptional coordinates -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Module Cap Saturation Replication
open Subdivision Tracks Wall Perimeter PortCut PotentialTable TableRegion TableEdit
open scoped Classical

namespace Patch

variable {F H I V : Type} {r x y n t k h b a : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Tracks.Mark D)} {q : F → H} {z : F → H × Bool}
    {B C X : Set (Site r)} {o : Site r}

variable {p : I → F} {f d g : Chart I (F ⊕ V)} {tag : F → H} {t' : F → H × Bool}
    {Y : Set V} {u : V} {L R : Set (F ⊕ V)}

/- The two chart observations below follow PortCutRefine.Results. -/
/-- Keeping a pivot's tag preserves all pivot entries of that row, hence
its entire physical part. -/
lemma physical_tag (ident : Identity (Sum.inl ∘ p) f)
    (parts : Supports (LinearMap.range f) q) (i : I) (e : F)
    (hit : entry f i (.inl e) ≠ 0) : q (p i) = q e := by
  obtain ⟨_,⟨y,rfl⟩,eq⟩ := parts (q (p i)) (entry f i) (LinearMap.mem_range_self f _)
  have same : y = Pi.single i 1 := by
    funext j
    rw [← ident y j]
    refine (congrFun eq (p j)).trans ?_
    by_cases mem : p j ∈ q ⁻¹' {q (p i)}
    · rw [Set.indicator_of_mem mem]
      exact ident _ j
    have ne : j ≠ i := by rintro rfl; exact mem rfl
    rw [Set.indicator_of_notMem mem,Pi.single_eq_of_ne ne]
  subst y
  by_contra ne
  exact hit ((congrFun eq e).trans (Set.indicator_of_notMem
    (show e ∉ q ⁻¹' {q (p i)} from Ne.symm ne) _))

lemma pivot_contact [Fintype I] {h : H} {v : V}
    (ident : Identity (Sum.inl ∘ p) f) (hit : meets (LinearMap.range f) q h v) :
    ∃ i, q (p i) = h ∧ entry f i (.inr v) ≠ 0 := by
  obtain ⟨_,⟨x,rfl⟩,off,live⟩ := hit
  have units : (∑ i, x i • (Pi.single i 1 : Bits I)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  by_contra! miss
  apply live
  rw [← units,map_sum,Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul,Pi.smul_apply]
  by_cases eq : q (p i) = h
  · exact (congrArg (x i • ·) (miss i eq)).trans (smul_zero _)
  have zero : x i = 0 := (ident x i).symm.trans (off _ eq)
  rw [zero,zero_smul]


lemma contact (id : Identity (Sum.inl ∘ p) f) (parts : Supports (LinearMap.range f) tag)
    (i) {v : V} (live : entry f i (.inr v) ≠ 0) :
    meets (LinearMap.range f) tag (tag (p i)) v := by
  refine ⟨entry f i,LinearMap.mem_range_self f _,?_,live⟩
  intro e diff
  exact by_contra fun nz ↦ diff (physical_tag id parts i e nz).symm

lemma correct [Fintype I] [Fintype V] (u : V) (Y : Set V)
    (ident : Identity (Sum.inl ∘ p) f) (small : loss f d ≤ k) :
    ∃ g, Identity (Sum.inl ∘ p) g ∧ EvenMarks (LinearMap.range g) ∧ loss f g ≤ k+1 ∧
      (∀ x e, e ∉ Sum.inr '' (insert u Y) → g x e = f x e) ∧
      ∀ x v, v ≠ u → v ∈ Y → g x (.inr v) = d x (.inr v) := by
  let W := (Sum.inr '' Y : Set (F ⊕ V))
  let m := f - (mask W).comp (f-d)
  have keep (x e) (off : e ∉ W) : m x e = f x e := by
    change f x e - W.indicator _ e = f x e
    rw [Set.indicator_of_notMem off,sub_zero]
  have ident' : Identity (Sum.inl ∘ p) m :=
    fun x i ↦ (keep x (.inl (p i)) (by simp [W])).trans (ident x i)
  have cost : loss f m ≤ k := by
    unfold m
    rw [loss,sub_sub_cancel,LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans small
  obtain ⟨g,id,ev,one,eq⟩ := parityFix u p m ident'
  refine ⟨g,id,ev,(loss_triangle f m g).trans (Nat.add_le_add cost one),?_,?_⟩
  · intro x e off
    rw [eq x e (fun a ↦ off ⟨u,Set.mem_insert _ _,a.symm⟩)]
    exact keep _ _ (fun h ↦ off (Set.image_mono (Set.subset_insert _ _) h))
  intro x v ne hit
  rw [eq x _ (fun a ↦ ne (Sum.inr.inj a))]
  change f x (.inr v) - W.indicator (f x - d x) (.inr v) = d x (.inr v)
  rw [Set.indicator_of_mem (show Sum.inr v ∈ W from ⟨v,hit,rfl⟩),Pi.sub_apply,sub_sub_cancel]

end Patch

end GroupOptimization.GeneralDeltaIP.Astra.Disk
