import GeneralDeltaIP.PortTree.Join

/-! # Projection of the joined solution and faithfulness at the centre -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

variable {H} {h n e : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {ρ : Coordinates N k ≃ Fin n}
  {w : Family N k} {z : Fin (S.cols H.u) → ℤ}

theorem offset {r : Fin N ⊕ Fin k} {v : Coordinates N k → ℤ} (hv : H.Plan r v)
    {a} (he : H.owner a ≠ r) : v (.inl a) = 0 := by
  by_contra h
  exact he (hv.support a h).2

theorem Compatible.project (c : H.Compatible z w) (tree : SignedModel T S) :
    T *ᵥ (H.join w ∘ Sum.inl) = 0 := by
  refine (tree.integer _).mpr ⟨Traces.port (H.join w), ?_⟩
  intro u
  obtain ⟨x, hx, h, read⟩ := c.joint u (mem_univ u)
  exact ⟨x, hx, h, fun j hj ↦ funext (read j hj)⟩

theorem Compatible.on (c : H.Compatible z w) : On H.F (H.join w ∘ Sum.inl) := by
  intro a ha
  by_contra nz
  exact ha ((c.plan (H.owner a)).support a nz).1

theorem Compatible.nonzero (c : H.Compatible z w) (extn : TreeExtension T S E ρ H.J)
    (live : ∃ r, (H.slot r).trace z ≠ 0) : H.join w ∘ Sum.inl ≠ 0 := by
  intro eq
  let y : Fin n → ℝ := fun i ↦ H.join w (ρ.symm i)
  have cast : y ∘ ρ = fun i ↦ (H.join w i : ℝ) := by ext; simp [y]
  have ker : realMatrix E *ᵥ y = 0 := by
    rw [extn.real, cast]
    exact ⟨Traces.castJoint H.valid c.joint ℝ, fun i hi ↦ by simp [y, c.pins i hi]⟩
  have vanish : y = 0 := extn.coupled.faithful y ker (by
    funext a
    have ha : H.join w (.inl a) = 0 := congrFun eq a
    simp [y, ha])
  have zero (i) : H.join w i = 0 := by
    have h := congrFun cast i
    simpa [vanish] using h.symm
  obtain ⟨r, hr⟩ := live
  apply hr
  rw [← c.matchAt]
  rcases r with i|j
  · have hi : w (.inl i) (.inl i) = 0 := by
      by_cases he : H.owner i = .inl i
      · simpa [join, he] using zero (.inl i)
      · exact offset (c.plan _) he
    funext a
    fin_cases a <;> simp [report, hi]
  · by_cases hj : S.incident H.u j
    · funext a
      simpa [report, hj, Traces.port, join, H.at_center hj] using zero (.inr (j,a))
    · simp [report, hj]

theorem kernel_zero {a : ℕ} (d : StarRefinement.Display a) : Kernel d (0 : Fin a → ℤ) := by
  cases d with
  | graphic _ _ | matrix _ _ => exact mulVec_zero _
  | cographic _ _ => exact ⟨0, by simp⟩

theorem detached (tree : SignedModel T S) {r : Fin N ⊕ Fin k}
    {v : Coordinates N k → ℤ} (plan : H.Plan r v) (zero : H.report r v = 0) :
    T *ᵥ (v ∘ Sum.inl) = 0 := by
  let w : Family N k := fun s ↦ if s = r then v else 0
  have c : H.Compatible 0 w := by
    refine ⟨kernel_zero _, ?_, ?_⟩
    · intro s
      by_cases e : s = r
      · subst s; simpa [w]
      · simpa [w, e] using Plan.zero H s
    · intro s
      by_cases e : s = r
      · subst s; simpa [w, slot_zero] using zero
      · simp [w, e, slot_zero]
  have proj : H.join w ∘ Sum.inl = v ∘ Sum.inl := by
    funext a
    by_cases e : H.owner a = r
    · simp [join, w, e]
    · simp [join, w, e, offset plan e]
  rw [← proj]
  exact c.project tree

end GroupOptimization.GeneralDeltaIP.Packing.Hub
