import GeneralDeltaIP.AstraDisk.AroundPole

/-! # Gluing finitely many fans to an embedded graph -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

abbrev Gleams {B : Type} (n : B → ℕ) := (s : B) × Fin (n s + 1)
abbrev Extended (E : Type) {B : Type} (n : B → ℕ) := E × Bool ⊕ Gleams n

variable {E V B : Type} {n : B → ℕ} {a b : E → V}
    {v : V → Plane} {p : Gleams n → V} {c : B → Plane}
    {u : E → Plane} {J : E × Bool → Set Plane} {U : B → Set Sphere}
    {Y : Gleams n → Set Plane} {L R : Extended E n → Set Plane} {z : Plane}

structure Caps (a b : E → V) (v : V → Plane) (u : E → Plane) (J : E × Bool → Set Plane)
    (U : B → Set Sphere) (p : Gleams n → V) : Prop extends Picture a b v u J where
  caps : ∀ s, Contacts (U s) (fun i ↦ v (p ⟨s,i⟩))
  apart : Pairwise fun s t ↦ Disjoint (closure (U s)) (closure (U t))
  enclosed : ∀ s, Disjoint (OnePoint.some '' ink v u J) (U s)

structure Crown (a b : E → V) (v : V → Plane) (u : E → Plane) (J : E × Bool → Set Plane)
    (U : B → Set Sphere) (p : Gleams n → V) (c : B → Plane) (Y : Gleams n → Set Plane) :
    Prop extends Caps a b v u J U p where
  wheel : ∀ s, Wheel (U s) (fun i ↦ v (p ⟨s,i⟩)) (c s) (fun i ↦ Y ⟨s,i⟩)

lemma Caps.build (h : Caps a b v u J U p) : ∃ c Y, Crown a b v u J U p c Y := by
  choose c Y w using fun s ↦ (h.caps s).wheel
  exact ⟨c,fun i ↦ Y i.1 i.2,h,w⟩

lemma Caps.same (h : Caps a b v u J U p) {s t : B} {z : Sphere}
    (m : z ∈ closure (U s)) (l : z ∈ closure (U t)) : s = t :=
  by_contra fun ne ↦ disjoint_left.mp (h.apart ne) m l

lemma Caps.rim (h : Caps a b v u J U p) (i : Gleams n) :
    (v (p i) : Sphere) ∈ closure (U i.1) := frontier_subset_closure ((h.caps _).onRim i.2)

lemma Caps.inj (h : Caps a b v u J U p) : Injective p := by
  rintro ⟨s,i⟩ ⟨t,j⟩ eq
  have e : s = t := h.same (h.rim ⟨s,i⟩) (eq.symm ▸ h.rim ⟨t,j⟩)
  subst t
  rw [show i = j from (h.caps s).inj (congrArg v eq)]

lemma Crown.off (h : Crown a b v u J U p c Y) (s) : c s ∉ ink v u J :=
  fun m ↦ disjoint_left.mp (h.enclosed s) (mem_image_of_mem _ m) (h.wheel s).pole

lemma Crown.inj (h : Crown a b v u J U p c Y) : Injective c := by
  intro s t eq
  exact h.same (subset_closure (h.wheel s).pole) (eq.symm ▸ subset_closure (h.wheel t).pole)

lemma Crown.sub (h : Crown a b v u J U p c Y) (i) (m : z ∈ Y i) :
    (z : Sphere) ∈ closure (U i.1) := by
  by_cases e : z = v (p i)
  · exact e.symm ▸ h.rim i
  exact subset_closure ((h.wheel i.1).inside i.2 ⟨m,e⟩)

lemma Crown.hit (h : Crown a b v u J U p c Y) (i) (m : z ∈ Y i)
    (l : z ∈ ink v u J) : z = v (p i) :=
  by_contra fun e ↦ disjoint_left.mp (h.enclosed i.1) (mem_image_of_mem _ l)
    ((h.wheel i.1).inside i.2 ⟨m,e⟩)

lemma Crown.cross (h : Crown a b v u J U p c Y) {i j} (ne : i ≠ j)
    (m : z ∈ Y i) (l : z ∈ Y j) : z = c i.1 := by
  have e := h.same (h.sub i m) (h.sub j l)
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  change s = t at e
  subst t
  exact ((h.wheel s).sep i j (fun d ↦ ne (congrArg (Sigma.mk s) d))).le ⟨m,l⟩

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
