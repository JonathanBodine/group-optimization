import GeneralDeltaIP.MarkOriginal.Basic

/-! # Restoring the original target blocks

A panel witness in the center already has the correct exterior readings.
On each target the discrepancy belongs to the private section, so the sum
of supported corrections completes the witness. Conversely, clearing just
the target slots produces a panel witness without changing any exterior.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Block Wing Function
open scoped Classical

namespace Actual

variable {ι : Type} {n : ℕ} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Fin n → Set ι} {e f : Fin n → Fin 3 → ι} {g : Fin n → Ports ι}
    {I H : Set ι}

theorem restore (layout : Layout D f) (ad : ∀ i, Adapts B (D i) I (e i) (g i))
    (apart : ∀ i, Disjoint H (D i)) :
    assembly B D f g (panel (center B I) H e f) ≤
      chop B (⋃ i, pad D f i)ᶜ ((I \ ⋃ i, D i) ∪ H) := by
  intro x hx
  obtain ⟨off,proj,mem⟩ := mem_assembly.mp hx
  obtain ⟨y,hy,pin,inside,outside⟩ := (panel_iff ad).mp mem
  choose z hz sub eq using fun i ↦ correction (ad i).1 (ad i).2.1 hy.1 (proj i) (inside i)
  obtain ⟨v,hv,zero,agree⟩ := merge layout hz sub
  refine chop_iff.mpr ⟨off,v + y,B.add_mem hv hy.1,?_,?_⟩
  · rintro a (⟨ha,out⟩ | ha)
    · have ya : y a = 0 := congrFun (LinearMap.mem_ker.mp hy.2) ⟨a,ha⟩
      simp [zero a out,ya]
    simp [zero a (off_H apart ha),pin a ha]
  intro a ha
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
  rcases hi with target | ⟨j,rfl⟩
  · simp [agree i a target,eq i a target]
  simp [zero _ (exterior layout i j),outside i j]

theorem clear (priv : ∀ i, Private B (D i) I)
    (layout : Layout D f) (ad : ∀ i, Adapts B (D i) I (e i) (g i))
    (apart : ∀ i, Disjoint H (D i)) :
    chop B (⋃ i, pad D f i)ᶜ ((I \ ⋃ i, D i) ∪ H) ≤
      assembly B D f g (panel (center B I) H e f) := by
  intro x hx
  obtain ⟨off,w,hw,pin,read⟩ := chop_iff.mp hx
  have target (i) (a) (ha : a ∈ D i) : x a = w a :=
    read a (Set.mem_iUnion.mpr ⟨i,.inl ha⟩)
  refine mem_assembly.mpr ⟨off,fun i ↦ mem_project.mpr
    ⟨w,hw,funext fun a ↦ (target i a a.property).symm⟩,?_⟩
  choose z hz sub eq using fun i ↦ (priv i w).exists
  obtain ⟨v,hv,zero,agree⟩ := merge layout hz sub
  have centered : w - v ∈ center B I := by
    refine ⟨B.sub_mem hw hv,LinearMap.mem_ker.mpr ?_⟩
    funext a
    apply sub_eq_zero.mpr
    by_cases ha : a.val ∈ ⋃ i, D i
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
      exact ((agree i _ hi).trans (eq i _ ⟨hi,a.property⟩)).symm
    exact (pin _ (.inl ⟨a.property,ha⟩)).trans (zero _ ha).symm
  refine (panel_iff ad).mpr ⟨w - v,centered,?_,?_,?_⟩
  · intro a ha
    simp [pin a (.inr ha),zero a (off_H apart ha)]
  · intro i j
    have sec : restrictCoords (ZMod 2) (D i) (z i) ∈ sectionSpace B (D i) :=
      mem_sectionSpace.mpr ⟨z i,hz i,funext fun a ↦ show z i a = 0 from
        by_contra fun ne ↦ a.property (sub i ne),rfl⟩
    have vanish := ((ad i).1.kernel _ (hz i)).mpr sec j
    rw [map_sub,(ad i).2.1 x w (target i) j,(ad i).2.1 v (z i) (agree i) j,vanish,sub_zero]
  intro i j
  have h := read (f i j) (Set.mem_iUnion.mpr ⟨i,.inr (Set.mem_range_self j)⟩)
  simp [h,zero _ (exterior layout i j)]

end Actual

theorem original : Original := by
  intro ι C _ _ n B p I c e f g H D hp layout ad apart
  exact le_antisymm (Actual.restore layout ad apart)
    (Actual.clear (fun i ↦ hp (c i)) layout ad apart)

end GroupOptimization.GeneralDeltaIP.Mark
