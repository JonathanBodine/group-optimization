import GeneralDeltaIP.RankError.Pin
import GeneralDeltaIP.Trace.Basic

/-! # Extending a partial regular graph

A trivial kernel on the left is equivalent to surjective reading on the
right in the dual. Pin in the dual while preserving that image, then
dualize back to obtain a larger regular space with bijective left reading.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.RankError

open Module Binary Replication

variable {X Y : Type} [Fintype X] [Fintype Y]
  {P : Submodule (ZMod 2) (X ⊕ Y → ZMod 2)}

private theorem dual_right_rank (P : Submodule (ZMod 2) (X ⊕ Y → ZMod 2)) :
    finrank (ZMod 2) (copies (dual P) Sum.inr) + finrank (ZMod 2) P =
      Fintype.card Y + finrank (ZMod 2) (copies P Sum.inl) := by
  classical
  have hc : (Set.range (Sum.inr : Y → X ⊕ Y))ᶜ = Set.range Sum.inl := by
    ext i
    cases i <;> simp
  have h := finrank_project_dual_add_finrank P (Set.range (Sum.inr : Y → X ⊕ Y))
  have he : Fintype.card Y = Fintype.card (Set.range (Sum.inr : Y → X ⊕ Y)) :=
    Fintype.card_congr (Equiv.ofInjective _ Sum.inr_injective)
  rw [hc, Trace.finrank_project_range, Trace.finrank_project_range, ← he] at h
  exact h

private theorem bijective_of_ranks (hd : finrank (ZMod 2) P = Fintype.card X)
    (hi : finrank (ZMod 2) (copies P Sum.inl) = finrank (ZMod 2) P) :
    Function.Bijective (fun x : P ↦ x.val ∘ Sum.inl) := by
  let f := read (ZMod 2) (Sum.inl : X → X ⊕ Y)
  have ht : P.map f = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top, finrank_pi]
    exact hi.trans hd
  have hs : Function.Surjective (f.comp P.subtype) := by
    intro y
    have hy : y ∈ P.map f := by rw [ht]; exact Submodule.mem_top
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨⟨x, hx⟩, he⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.comp P.subtype)
    (by rw [hd, finrank_pi])).mpr hs, hs⟩

theorem extend_regular (hp : Regular P)
    (hi : finrank (ZMod 2) (copies P Sum.inl) = finrank (ZMod 2) P) :
    ∃ R ≥ P, Regular R ∧ Function.Bijective (fun x : R ↦ x.val ∘ Sum.inl) := by
  obtain ⟨Q, hq, hreg, he, hd⟩ := regular_same_image hp.dual
    (read (ZMod 2) (Sum.inr : Y → X ⊕ Y))
  change copies Q Sum.inr = copies (dual P) Sum.inr at he
  change finrank (ZMod 2) Q = finrank (ZMod 2) (copies (dual P) Sum.inr) at hd
  have h := dual_right_rank P
  rw [hi] at h
  have hdim := hd.trans (Nat.add_right_cancel h)
  have hr := finrank_add_finrank_dual Q
  rw [Fintype.card_sum] at hr
  refine ⟨dual Q, ?_, hreg.dual, bijective_of_ranks (by omega) ?_⟩
  · simpa only [dual_dual] using dual_antitone hq
  · have hr' := dual_right_rank (dual Q)
    rw [dual_dual, he] at hr'
    omega

end GroupOptimization.GeneralDeltaIP.RankError
