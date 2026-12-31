import GeneralDeltaChallenges.SlotActive

/-! # Propagating a direction between groups active at the same slot -/

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset PathMarks
open scoped Classical

namespace Direction

variable {s m k : ℕ} {g : Fin m → Fin k} {α : Type} {x y : Fin s → Fin m → α}
    {A : Finset (Fin k)} {u v : Fin k} {i L : Fin s}

def closed (g : Fin m → Fin k) (x : Fin s → Fin m → α) (C : Set (Fin k)) :=
  ∀ L u v, u ∈ active g (x L) → v ∈ active g (x L) → u ∈ C → v ∈ C

def component (g : Fin m → Fin k) (x : Fin s → Fin m → α) (A : Finset (Fin k)) :
    Set (Fin k) := {u | ∀ C, closed g x C → (A : Set (Fin k)) ⊆ C → u ∈ C}

theorem inclusion (h : u ∈ A) : u ∈ component g x A := fun _ _ sub ↦ sub h

private theorem propagate {C : Set (Fin k)} (h : closed g x C)
    (hit : u ∈ component g x (active g (x i))) (inside : u ∈ C) :
    component g x (active g (x i)) ⊆ C := by
  intro v hv
  apply hv C h
  intro w hw
  by_contra out
  apply (show u ∉ C from hit Cᶜ (fun j a b ha hb aout bin ↦ aout (h j b a hb ha bin))
    (fun a ha ain ↦ out (h i a w ha hw ain))) inside

private theorem component_closed (g : Fin m → Fin k) (x : Fin s → Fin m → α)
    (A : Finset (Fin k)) : closed g x (component g x A) := by
  intro j a b ha hb h C hc sub
  exact hc j a b ha hb (h C hc sub)

theorem component_eq {j : Fin s} (hi : u ∈ component g x (active g (x i)))
    (hj : u ∈ component g x (active g (x j))) :
    component g x (active g (x i)) = component g x (active g (x j)) :=
  Set.Subset.antisymm (propagate (component_closed g x _) hi hj)
    (propagate (component_closed g x _) hj hi)

theorem witness {w : Fin m → α} (h : u ∈ active g w) :
    ∃ j l, g j = u ∧ g l = u ∧ w j ≠ w l := (mem_filter.mp h).2

/-- An active group at the second slot that is inactive at the first
must take the first cover value throughout. -/
private theorem forced {p q : α} (cover : ∀ a, x i a = p ∨ x L a = q)
    (inactive : u ∉ active g (x i)) (live : u ∈ active g (x L)) :
    ∀ j, g j = u → x i j = p := by
  intro j hj
  have fixed (a) (ha : g a = u) : x i a = x i j := by
    by_contra ne
    exact inactive (mem_filter.mpr ⟨mem_univ _,a,j,ha,hj,ne⟩)
  obtain ⟨a,b,ha,hb,diff⟩ := witness live
  by_contra ne
  have val (l) (hl : g l = u) : x L l = q :=
    (cover l).resolve_left (fun e ↦ ne ((fixed l hl).symm.trans e))
  exact diff ((val a ha).trans (val b hb).symm)

private theorem face {C : Finset (Fin k)} (h : i ∈ occurs g x C) :
    active g (x i) = C := (mem_filter.mp h).2

private theorem cover_at (ok : compatible univ x) (hi : i ∈ occurs g x A)
    (outside : v ∉ A) (live : v ∈ active g (x L)) :
    ∃ p q, (∀ a, x i a = p ∨ x L a = q) ∧
      ∀ w, w ∉ A → w ∈ active g (x L) → ∀ j, g j = w → x i j = p := by
  have ne : i ≠ L := by
    rintro rfl
    exact outside (face hi ▸ live)
  obtain ⟨p,q,h⟩ := ok i (mem_univ _) L (mem_univ _) ne
  exact ⟨p,q,h,fun w off hw ↦ forced h (by rwa [face hi]) hw⟩

theorem copyToward {a : Fin m} (source : g a ∈ A ∨ toward g x A (g a))
    (same : ∀ i ∈ occurs g x A, ∀ j, g j = u → x i j = x i a) : toward g x A u := by
  rcases source with inside | ⟨b,hb,fixed⟩ | ⟨J,var,aim⟩
  · exact Or.inl ⟨a,mem_filter.mpr ⟨mem_univ _,inside⟩,same⟩
  · exact Or.inl ⟨b,hb,fun i hi j hj ↦ (same i hi j hj).trans (fixed i hi a rfl)⟩
  refine Or.inr ⟨J,var,fun i hi j hj ↦ ?_⟩
  rw [same i hi j hj]
  exact aim i hi a rfl

theorem directs (ok : compatible univ x) (A : Finset (Fin k)) :
    closed g x {u | u ∈ A ∨ toward g x A u} := by
  intro L u v hu hv step
  change v ∈ A ∨ toward g x A v
  by_cases h : v ∈ A
  · exact Or.inl h
  right
  obtain ⟨a,b,ha,hb,diff⟩ := witness hu
  by_cases hit : u ∈ A
  · have mem (j) (hj : g j = u) : j ∈ carrier g A :=
      mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hit⟩
    refine Or.inr ⟨L,⟨a,mem a ha,b,mem b hb,diff⟩,fun i hi j hj ↦ ?_⟩
    obtain ⟨p,q,cover,read⟩ := cover_at ok hi h hv
    rw [read v h hv j hj]
    exact ⟨q,fun l _ ↦ cover l⟩
  apply copyToward (a := a) (by rw [ha]; exact step)
  intro i hi j hj
  obtain ⟨p,_,_,read⟩ := cover_at ok hi h hv
  exact (read v h hv j hj).trans (read u hit hu a ha).symm

end Direction

end GroupOptimization.GeneralDeltaIP.PathSlots
