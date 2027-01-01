import GeneralDeltaChallenges.AstraDiskMaps
import GeneralDeltaIP.AstraDisk.SectorLabels
import GeneralDeltaIP.AstraDisk.Spokes
import GeneralDeltaIP.AstraDisk.FaceChart

/-! # A polygonal fan into a vacant cap, allowing even a singleton list -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V I B : Type} {n m k : ℕ} {a b : E → V}
    {v : V → Plane} {p : I → V} {t : I → B} {c : B → Plane}
    {u : E → Plane} {J : E × Bool → Set Plane} {A : Set Plane}
    {U W C : Set Sphere} {x : Fin (n+1) → Plane}
    {w : Plane} {Y : Fin (n+1) → Set Plane} {G : Set Sphere → Set Sphere}
    {F : Sphere → Set Sphere} {X : Set Sphere}

lemma Jordan_another (h : Jordan C) {z : Sphere} (p : z ∈ C) :
    ∃ y ∈ C, y ≠ z := by
  let e := h.some
  let x := e ⟨z,p⟩
  have norm : ‖x.val‖ = 1 := by simp [Rim]
  let y : ↥Rim := ⟨-x.val,by simp [Rim,norm]⟩
  refine ⟨_,(e.symm y).property,?_⟩
  intro eq
  have k : e.symm y = ⟨z,p⟩ := Subtype.ext eq
  have same : -x.val = x.val := congrArg Subtype.val (e.symm_apply_eq.mp k)
  have zero : x.val = 0 := by linear_combination (norm := module) (-1/2:ℝ) • same
  simp [zero] at norm

structure Wheel (U : Set Sphere) (x : Fin (n+1) → Plane) (w : Plane)
    (Y : Fin (n+1) → Set Plane) : Prop where
  contacts : Contacts U x
  pole : (w : Sphere) ∈ U
  arc : ∀ i, PolySet (Y i) ∧ Arm w (x i) (Y i)
  inside : ∀ i, Y i \ {x i} ⊆ finitePart U
  sep : ∀ i j, i ≠ j → Y i ∩ Y j = {w}
  sectors : 0 < n → ∃ F G, Fan (range (rimPoint x)) (frontier U) w U F G ∧
    ∀ i, OnePoint.some '' Y i = F (rimPoint x i)

lemma Contacts.wheel (h : Contacts U x) : ∃ w Y, Wheel U x w Y := by
  have base : range (rimPoint x) ⊆ frontier U := by
    rintro _ ⟨i,rfl⟩
    exact h.onRim i
  have inj : Injective (rimPoint x) := OnePoint.coe_injective.comp h.inj
  have ex : ∃ X, range (rimPoint x) ⊆ X ∧ X ⊆ frontier U ∧ X.Finite ∧ X.Nontrivial ∧
      (0 < n → X = range (rimPoint x)) := by
    by_cases k : 0 < n
    · let i : Fin (n+1) := ⟨1,by omega⟩
      refine ⟨_,Subset.rfl,base,finite_range _,⟨_,mem_range_self 0,_,mem_range_self i,?_⟩,fun _ ↦ rfl⟩
      intro eq
      have e := congrArg Fin.val (inj eq)
      exact Nat.zero_ne_one e
    obtain ⟨z,hz,ne⟩ := Jordan_another h.circle (h.onRim 0)
    exact ⟨insert z _,subset_insert ..,insert_subset hz base,(finite_range _).insert z,
      ⟨z,mem_insert ..,_,mem_insert_of_mem _ (mem_range_self 0),ne⟩,fun m ↦ (k m).elim⟩
  obtain ⟨X,sub,near,fin,many,eq⟩ := ex
  obtain ⟨w,p,F,G,fan,inc⟩ := spokes _ h.polygon h.circle _ h.side _ near fin many
  have mem (i) : rimPoint x i ∈ X := sub (mem_range_self i)
  choose S s k using fun i ↦ (fan.spoke _ ⟨h.onRim i,mem i⟩).1
  refine ⟨w,fun i ↦ carrier (S i),h,p,?_,?_,?_,?_⟩
  · intro i
    refine ⟨⟨_,s i,rfl⟩,?_⟩
    unfold Arm
    rw [k]
    exact (fan.spoke _ ⟨h.onRim i,mem i⟩).2.1
  · intro i a m
    exact inc _ (mem i) ⟨(k i).le (mem_image_of_mem _ m.1),
      fun e ↦ m.2 (OnePoint.coe_injective (mem_singleton_iff.mp e))⟩
  · intro i j ne
    have e := fan.meet _ ⟨h.onRim i,mem i⟩ _ ⟨h.onRim j,mem j⟩ (fun r ↦ ne (inj r))
    apply (image_injective.mpr OnePoint.coe_injective)
    rw [image_inter OnePoint.coe_injective,k,k,image_singleton,e]
  intro l
  exact ⟨F,G,eq l ▸ fan,k⟩

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
