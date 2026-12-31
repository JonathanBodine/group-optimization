import GeneralDeltaChallenges.LaminarRun
import GeneralDeltaIP.LaminarRamsey.Results
import GeneralDeltaIP.LaminarPreserve.Results

/-! # A bounded partition into compatible sets of columns -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations

private theorem restore_initial {I J : Type} {f : J → Bits I} {R S : Set J}
    {P Q : Set (Set I)} (fine : refines f R S P Q) (done : initial f S Q) :
    initial f R Q := by
  intro A ha i hi j hj all
  obtain ⟨x, hx, ix, jx⟩ := all 0 0
  obtain ⟨y, hy, iy, jy⟩ := all 1 1
  have kept {l} (hl : l ∈ R) (zero : f l x = 0) (one : f l y = 1) : l ∈ S := by
    by_contra off
    have eq := (fine.2 A ha).2 l ⟨hl, off⟩ x hx y hy
    exact zero_ne_one (zero.symm.trans (eq.trans one))
  exact done A ha i (kept hi ix iy) j (kept hj jx jy) all

theorem firstPartition_of_run (run : Run) : FirstPartition := by
  intro k hk
  obtain ⟨t, force⟩ := thinSamples 2 4 k hk
  refine ⟨(2^2)^t + 4*t, ?_⟩
  intro I J _ _ f avoid
  have apart : parts ({Set.univ} : Set (Set I)) := Set.pairwise_singleton _ _
  have step (R : Set J) (P : Set (Set I)) (_ : parts P) (_ : True)
      (bad : ¬initial f R P) : ∃ p : Sample f 2 4, taken p R P ∧ True := by
    obtain ⟨p, hp⟩ := firstSample f R P bad
    exact ⟨p, hp, trivial⟩
  rcases run f 2 4 (fun _ _ ↦ True) (initial f) step t Set.univ {Set.univ} apart trivial
      with ⟨s, _, laterS⟩ | ⟨S, Q, stage, _, done⟩
  · exact (avoid (force f s laterS)).elim
  let X := Set.univ \ (⋃₀ Q)
  let extras := (fun x ↦ ({x} : Set I)) '' X
  have missing (x : I) (hx : x ∈ X) (A : Set I) (ha : A ∈ Q) : x ∉ A :=
    fun hit ↦ hx.2 ⟨A, ha, hit⟩
  refine ⟨Q ∪ extras, ?_, ?_, ?_, ?_⟩
  · intro A ha B hb ne
    rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb with hb | ⟨y, hy, rfl⟩
    · exact stage.apart ha hb ne
    · exact Set.disjoint_singleton_right.mpr (missing y hy A ha)
    · exact Set.disjoint_singleton_left.mpr (missing x hx B hb)
    exact Set.disjoint_singleton.mpr (fun eq ↦ ne (eq ▸ rfl))
  · have small : Q.ncard ≤ (2^2)^t := by simpa using stage.size
    have few : X.ncard ≤ 4*t := by simpa only [Set.sUnion_singleton] using stage.cols
    exact (Set.ncard_union_le Q extras).trans
      (Nat.add_le_add small (le_trans Set.ncard_image_le few))
  · apply Set.eq_univ_of_forall
    intro x
    by_cases h : x ∈ ⋃₀ Q
    · obtain ⟨A, ha, hx⟩ := h
      exact ⟨A, .inl ha, hx⟩
    exact ⟨{x}, .inr ⟨x, ⟨Set.mem_univ _, h⟩, rfl⟩, rfl⟩
  intro A ha
  rcases ha with ha | ⟨x, _, rfl⟩
  · exact restore_initial stage.fine done A ha
  intro i _ j _ all
  obtain ⟨_, rfl, zero, _⟩ := all 0 0
  obtain ⟨_, rfl, one, _⟩ := all 1 1
  exact zero_ne_one (zero.symm.trans one)

end GroupOptimization.GeneralDeltaIP.Laminar
