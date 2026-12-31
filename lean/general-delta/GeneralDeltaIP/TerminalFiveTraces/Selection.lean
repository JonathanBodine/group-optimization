import GeneralDeltaChallenges.TerminalFiveTraces
import GeneralDeltaIP.TerminalFive.Basic

/-! # Realizing individual vectors of a selected boundary span

A proper span through the exceptional point has at most four points. It
contains zero, the exceptional point, and at least two selected generators.
Those exhaust the plane, so the omitted point is outside it.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal.FiveTraces

open Relations

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {N : Type} [Fintype N] {S X Y C : Set K} {Q B : Submodule (ZMod 2) K}
    {v : K →ₗ[ZMod 2] Bits N} {w d z : K}

theorem plane (dim : rk B = 3) (nw : w ≠ 0) (choice : Choice X Q B w d)
    (sub : C ⊆ five B w d) (proper : lin C ≠ B) (hw : w ∈ lin C) :
    Plane X B w (lin C) := by
  have le : lin C ≤ B := Submodule.span_le.mpr fun _ hx ↦ (sub hx).1
  have bound := Five.smaller dim le proper
  have ne : C.Nonempty := by
    by_contra no
    rw [Set.not_nonempty_iff_eq_empty.mp no,lin,Submodule.span_empty,Submodule.mem_bot] at hw
    exact nw hw
  obtain ⟨x,hx⟩ := ne
  have many : 2 ≤ C.ncard := by
    by_contra! low
    have only := Set.ncard_le_one_iff_subsingleton.mp (Nat.le_of_lt_succ low)
    have inc : C ⊆ {x} := fun _ hy ↦ only hy hx
    exact (one_point (Submodule.span_mono inc hw)).elim nw (sub hx).2.2.1.symm
  let D := insert w (insert (0 : K) C)
  have size : 4 ≤ D.ncard := by
    have off : w ∉ insert 0 C := fun h ↦ (sub (h.resolve_left nw)).2.2.1 rfl
    unfold D
    rw [Set.ncard_insert_of_notMem off,
      Set.ncard_insert_of_notMem (show (0 : K) ∉ C from fun h ↦ (sub h).2.1 rfl)]
    omega
  have inc : D ⊆ (lin C : Set K) :=
    Set.insert_subset hw (Set.insert_subset (Submodule.zero_mem _) Submodule.subset_span)
  have top : (lin C : Set K).ncard ≤ 4 := by
    rw [Five.card]
    exact Nat.pow_le_pow_right (n := 2) (by decide) bound
  have all := Set.eq_of_subset_of_ncard_le inc (top.trans size)
  have rank : rk (lin C) = 2 := by
    have low := size.trans (Set.ncard_le_ncard inc)
    rw [Five.card] at low
    have rev : 2 ≤ rk (lin C) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp low
    exact le_antisymm bound rev
  apply choice.2.2.2.1 _ le rank hw
  intro hit
  have mem : d ∈ D := all.ge hit
  exact (sub ((mem.resolve_left choice.2.2.1).resolve_left choice.2.1)).2.2.2 rfl

theorem select (cut : Split S X Y Q B) (interface : Interface X B v)
    (sp : special B v w) (choice : Choice X Q B w d) (sub : C ⊆ five B w d)
    (hz : z ∈ lin C) : ∃ D ⊆ X, z ∈ lin D ⊓ B ∧ lin D ⊓ B ≤ lin C := by
  have le : lin C ≤ B := Submodule.span_le.mpr fun _ hx ↦ (sub hx).1
  by_cases eq : z = w
  · by_cases full : lin C = B
    · have incl : B ≤ lin X := cut.meet.le.trans inf_le_left
      rw [full]
      exact ⟨X,Set.Subset.rfl,⟨incl (le hz),le hz⟩,inf_le_right⟩
    obtain ⟨D,hd,realize⟩ := (plane cut.rank sp.2.1 choice sub full (eq ▸ hz)).2.2.2
    exact ⟨D,hd,realize.ge hz,realize.le⟩
  obtain ⟨D,hd,line⟩ := interface.lines z (le hz) ((sp.2.2.2 _ (le hz)).mpr eq)
  exact ⟨D,hd,line.ge (Submodule.mem_span_singleton_self z),
    line.le.trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz))⟩

end GroupOptimization.GeneralDeltaIP.Terminal.FiveTraces
