import GeneralDeltaChallenges.MirrorContraction
import GeneralDeltaIP.Mirror.Packing

/-! # Pulling back a packing through connected fibers

Ignore fibers over fixed points. A walk starting at a nonfixed point
can be lifted with prescribed endpoints by connecting each incoming
edge to the next outgoing edge within the fiber. Thus every bad set
has a nonempty bad lift, and disjoint sets have disjoint lifts.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

namespace Mirror.Contraction

variable {V U : Type} [Fintype V] {G : Mirror V} {J : Mirror U} {π : V → U}
  {S T : Finset U}

private def pull (J : Mirror U) (π : V → U) (S : Finset U) : Finset V :=
  (J.survives π).filter fun x ↦ π x ∈ S

private theorem mem_pull {x : V} :
    x ∈ pull J π S ↔ J.rev (π x) ≠ π x ∧ π x ∈ S := by
  simp [pull, survives]

private theorem within (h : G.Contraction J π) {u : U} (hu : u ∈ S) (ne : J.rev u ≠ u)
    {x y : V} (hx : π x = u) (hy : π y = u) : ∃ n, G.Walk (pull J π S) n x y := by
  obtain ⟨n, path⟩ := h.2.2.2 x y (hx.trans hy.symm) (hx.symm ▸ ne)
  refine ⟨n, path.mono ?_⟩
  intro z hz
  rw [mem_pull, (mem_filter.mp hz).2, hx]
  exact ⟨ne, hu⟩

private theorem lift_walk (h : G.Contraction J π) {n : ℕ} {u v : U}
    (path : J.Walk S n u v) (ne : J.rev u ≠ u)
    {x y : V} (hx : π x = u) (hy : π y = v) : ∃ k, G.Walk (pull J π S) k x y := by
  induction path generalizing x with
  | here hu => exact within h hu ne hx hy
  | step hu edge _ ih =>
    obtain ⟨a, b, ha, hb, ab⟩ := h.2.2.1 _ _ edge
    obtain ⟨_, first⟩ := within h hu ne hx ha
    obtain ⟨_, last⟩ := ih (J.free (J.symm edge)) hb hy
    exact ⟨_, first.trans (.step first.right ab last)⟩

private theorem pull_bad (h : G.Contraction J π) (bad : J.Bad S) : G.Bad (pull J π S) := by
  obtain ⟨_, v, ne, _, _, path⟩ := bad
  obtain ⟨x, rfl⟩ := h.1 v
  obtain ⟨k, lifted⟩ := lift_walk h path ne rfl (h.2.1 x)
  have free : G.rev x ≠ x := fun eq ↦ ne ((h.2.1 x).symm.trans (congrArg π eq))
  exact ⟨k, x, free, k, le_rfl, lifted⟩

private theorem pull_stable (h : G.Contraction J π) (stable : J.Stable S) :
    G.Stable (pull J π S) := by
  intro x hx
  obtain ⟨ne, mem⟩ := mem_pull.mp hx
  rw [mem_pull, h.2.1, J.rev_rev]
  exact ⟨Ne.symm ne, stable _ mem⟩

private theorem pull_disjoint (J : Mirror U) (π : V → U) (dis : Disjoint S T) :
    Disjoint (pull J π S) (pull J π T) :=
  disjoint_left.mpr fun _ x y ↦ disjoint_left.mp dis (mem_pull.mp x).2 (mem_pull.mp y).2

end Mirror.Contraction

open Mirror.Contraction

theorem packingContraction : PackingContraction := by
  intro V U _ _ G J π h q pack A valid apart
  have inj : Set.InjOn (pull J π) (A : Set (Finset U)) := by
    intro X hx Y hy eq
    by_contra ne
    obtain ⟨x, mem⟩ := (pull_bad h (valid X hx).2.2).nonempty
    exact disjoint_left.mp (pull_disjoint J π (apart X hx Y hy ne)) mem (eq ▸ mem)
  rw [← card_image_of_injOn inj]
  apply pack
  · intro X hx
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hx
    obtain ⟨_, stable, bad⟩ := valid S hs
    exact ⟨filter_subset _ _, pull_stable h stable, pull_bad h bad⟩
  intro X hx Y hy ne
  obtain ⟨S, hs, rfl⟩ := mem_image.mp hx
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hy
  exact pull_disjoint J π (apart S hs T ht (fun eq ↦ ne (congrArg _ eq)))

end GroupOptimization.GeneralDeltaIP.Gain
