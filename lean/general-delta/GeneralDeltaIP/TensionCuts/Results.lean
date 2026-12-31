import GeneralDeltaChallenges.TensionPacking
import GeneralDeltaIP.FlowPacking.Results

/-!
# Packing upper cuts by their binary tensions

The potential equal to one on an upper set and zero elsewhere is monotone.
Its edge differences select exactly the allowed labels entering that set.
Connectivity ensures that a proper cut gives a nonzero word.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain

private theorem cut_word {V : Type} [Preorder V] {N h : ℕ} {tail head : Fin N → V}
    {F : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ}
    (s : TensionSystem tail head F T) {U : Set V} (hu : UpCut U)
    {S : Finset (Fin N)} (cross : ∀ e ∈ F, tail e ∉ U → head e ∈ U → e ∈ S) :
    ∃ x, PositiveWord T F x ∧ On S x := by
  classical
  let g : V → ℤ := fun v ↦ if v ∈ U then 1 else 0
  let x : Fin N → ℤ := fun e ↦ if e ∈ F ∧ tail e ∉ U ∧ head e ∈ U then 1 else 0
  have supp : On F x := fun e he ↦ by simp [x, he]
  have bits (e) : x e = 0 ∨ x e = 1 := by unfold x; split <;> simp
  refine ⟨x, ⟨supp, bits, (s.kernel x supp bits).mpr ⟨g, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro u v h
    by_cases h' : u ∈ U
    · simp [g, h', hu.1 h h']
    simp only [g, ite_eq_right h']
    exact ite_nonneg zero_le_one le_rfl
  · intro e he
    by_cases ht : tail e ∈ U
    · simp [g, x, ht, hu.1 (s.rises e he) ht]
    simp [g, x, ht, he]
  · obtain ⟨e, he, ht, hh⟩ := s.connected U hu
    intro zero
    simpa [x, he, ht, hh] using congrFun zero e
  · intro e he
    exact ite_eq_right (fun h ↦ he (cross e h.1 h.2.1 h.2.2))

theorem TensionSystem.cuts {V : Type} [Preorder V] [DecidableEq V] {N h k : ℕ}
    {tail head : Fin N → V} {F : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ}
    (s : TensionSystem tail head F T)
    (lim : PackLimit T F k) : CutLimit (fun i : F ↦ ({tail i, head i} : Finset V)) k := by
  classical
  intro n U cuts unique
  let S (i : Fin n) := F.filter (fun e ↦ tail e ∉ U i ∧ head e ∈ U i)
  have lift (i) : ∃ x, PositiveWord T F x ∧ On (S i) x :=
    cut_word s (cuts i) (fun _ he ht hh ↦ mem_filter.mpr ⟨he, ht, hh⟩)
  refine limit_of_lifts lim (P := fun A ↦ ∃ x, PositiveWord T F x ∧ On A x)
    (fun _ h ↦ h) n S lift ?_
  intro i j ne
  apply disjoint_left.mpr
  intro e hi hj
  obtain ⟨he, ti, hi⟩ := mem_filter.mp hi
  obtain ⟨_, tj, hj⟩ := mem_filter.mp hj
  exact ne (unique ⟨e, he⟩ i j
    ⟨⟨head e, by simp, hi⟩, ⟨tail e, by simp, ti⟩⟩
    ⟨⟨head e, by simp, hj⟩, ⟨tail e, by simp, tj⟩⟩)

end GroupOptimization.GeneralDeltaIP.Packing
