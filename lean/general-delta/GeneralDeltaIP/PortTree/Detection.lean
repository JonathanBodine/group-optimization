import GeneralDeltaIP.PortTree.Restrict
import GeneralDeltaIP.PortTree.Discard
import GeneralDeltaIP.CrossWitness.Results

/-!
# A visible circuit gives a nonzero reading

If every reading is zero, choose any active coordinate. Its
restriction to the owning side would be a positive solution. By
minimality it would contain the entire support, contrary to visibility.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

variable {H} {w : Coordinates N k → ℤ} {z : Fin (S.cols H.u) → ℤ}
  {h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

theorem Source.detect (src : H.Source w z) (tree : SignedModel T S)
    (hx : PositiveCircuit T H.F (w ∘ Sum.inl))
    (vis : Visible S H.home H.u (used (w ∘ Sum.inl))) :
    ∃ r, (H.slot r).trace z ≠ 0 := by
  by_contra! zero
  obtain ⟨a, ha⟩ := vis.1
  have nz : w (.inl a) ≠ 0 := (mem_filter.mp ha).2
  let r := H.owner a
  let v := H.select r w
  have val : v (.inl a) = w (.inl a) := by simp [v, select, r]
  have off : H.report r v = 0 := (src.reports r).trans (zero r)
  have he : ∃ j, H.owner a = .inr j := by
    cases e : H.owner a with
    | inr j => exact ⟨j, rfl⟩
    | inl i =>
      obtain ⟨rfl, _⟩ := H.own_left.mp e
      have he : r = .inl a := e
      rw [he] at off
      exact (nz (val.symm.trans (congrFun off 0))).elim
  obtain ⟨j, eq⟩ := he
  obtain ⟨i, hi, out⟩ := vis.2 j (H.own_right.mp eq).1
  have part : H.Plus r v := src.restrict r
  have ker := detached tree part.1 off
  have real : realMatrix T *ᵥ realGain (v ∘ Sum.inl) = 0 := by
    rw [real_image, ker]
    ext
    simp [realGain]
  have pos (l) : 0 ≤ realGain (v ∘ Sum.inl) l := Int.cast_nonneg (part.2 l)
  have ne : realGain (v ∘ Sum.inl) ≠ 0 := fun h ↦ nz (by
    simpa [realGain, val] using congrFun h a)
  have sub (l) (hl : (w ∘ Sum.inl) l = 0) : realGain (v ∘ Sum.inl) l = 0 := by
    change w (.inl l) = 0 at hl
    simp [v, realGain, select, hl]
  have diff : H.owner i ≠ r := fun e ↦ out (H.own_right.mp (e.trans eq)).2
  exact (mem_filter.mp hi).2 (hx.2 _ pos ne real sub i (by simp [v, realGain, select, diff]))

theorem Source.offers {n : ℕ} (src : H.Source w z) (ρ : Coordinates N k ≃ Fin n)
    {y : Fin n → ℝ} (hy : ∀ d, y (ρ d) = (w d : ℝ))
    (clean : ∀ j ∈ H.discard ρ, y j = 0) (r) :
    (H.ports ρ).allow r ((H.slot r).trace z) := by
  by_cases h : H.Bad r
  · have he : (H.slot r).trace z = 0 := by
      funext i
      have mem : tag ρ r i ∈ H.discard ρ := mem_biUnion.mpr
        ⟨r, mem_filter.mpr ⟨mem_univ _, h⟩, mem_image_of_mem _ (mem_univ _)⟩
      have le := src.bound ρ hy r i
      rw [clean _ mem, abs_zero] at le
      simpa using le
    rw [he]
    exact H.allow_zero ρ _
  · exact ⟨⟨z,rfl⟩, _, ⟨src.restrict r, fun hb ↦ (h hb).elim⟩, src.reports r⟩

end GroupOptimization.GeneralDeltaIP.Packing.Hub
