import GeneralDeltaIP.Lipschitz.Extension

/-! # Losing at most one list entry when a coefficient is removed

Discard the last index whose parameter uses the new row, or an arbitrary
index if none does. Clear each earlier use by subtracting the discarded
parameter. The correction comes strictly later, so it leaves every
required pairing unchanged. Full disjointness is also preserved.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Binary

variable {ι : Type} {r k : ℕ}

private theorem clear_last (t : Fin (k+1) → Fin (r+1) → ZMod 2) :
    ∃ p : Fin (k+1), ∀ j ≠ p, ∃ u : Fin (r+1) → ZMod 2,
      u 0 = 0 ∧ (u = t j ∨ (j < p ∧ u = t j - t p)) := by
  let F := Finset.univ.filter (fun j => t j 0 ≠ 0)
  by_cases h : F.Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image F id h
    have hone : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have hp1 := hone _ (Finset.mem_filter.mp hp).2
    refine ⟨p, fun j hj => ?_⟩
    by_cases hz : t j 0 = 0
    · exact ⟨_, hz, Or.inl rfl⟩
    have hle : j ≤ p := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    exact ⟨t j - t p, by simp [hp1, hone _ hz], Or.inr ⟨lt_of_le_of_ne hle hj, rfl⟩⟩
  · refine ⟨0, fun j _ => ⟨t j, ?_, Or.inl rfl⟩⟩
    by_contra hn
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩

variable [Fintype ι] {A : Matrix (Fin r) ι ℤ} {v : ι → ZMod 2}
  {x : Fin (k+1) → ι → ZMod 2} {t : Fin (k+1) → Fin (r+1) → ZMod 2}

theorem IsList.shorten (h : IsList (extendRow A v) x t) :
    ∃ y : Fin k → ι → ZMod 2, ∃ s, IsList A y s ∧
      ((∀ i j, Apart (x i) (cocycle (extendRow A v) (t j))) →
        ∀ i j, Apart (y i) (cocycle A (s j))) := by
  obtain ⟨p, hp⟩ := clear_last t
  choose u hu hz using fun j => hp _ (p.succAbove_ne j)
  let f := p.succAbove
  let s := fun j i => u j (Fin.succ i)
  have hmono : StrictMono f := Fin.strictMono_succAbove p
  have hdis (i : Fin (k+1)) (j : Fin k)
      (ha : ∀ m, f j ≤ m → Apart (x i) (cocycle (extendRow A v) (t m))) :
      Apart (x i) (cocycle A (s j)) := by
    unfold s
    rw [cocycle_tail A v (hu j)]
    rcases hz j with he | ⟨hlt, he⟩
    · rw [he]
      exact ha _ le_rfl
    · rw [he, cocycle, sub_vecMul]
      intro e hn
      exact sub_eq_zero.mpr ((ha _ le_rfl e hn).trans (ha _ hlt.le e hn).symm)
  have heq (i j : Fin k) (hij : i ≤ j) :
      pairing A (x (f i)) (s j) = pairing (extendRow A v) (x (f i)) (t (f j)) := by
    unfold s
    rw [pairing_tail A v _ (hu j)]
    rcases hz j with he | ⟨hlt, he⟩
    · rw [he]
    · have hupp := h.upper _ p (lt_of_le_of_lt (hmono.monotone hij) hlt)
      rw [he, pairing, sub_dotProduct]
      rw [pairing] at hupp
      rw [hupp, sub_zero]
      rfl
  refine ⟨x ∘ f, s, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hc := h.cycle (f i)
    rw [extendRow_space] at hc
    exact dual_antitone le_sup_left hc
  · intro i j hij
    exact hdis _ _ (fun m hm => h.apart _ _ ((hmono.monotone hij).trans hm))
  · intro i
    rw [Function.comp_apply, heq i i le_rfl]
    exact h.diagonal _
  · intro i j hij
    rw [Function.comp_apply, heq i j hij.le]
    exact h.upper _ _ (hmono hij)
  · exact fun hall i j => hdis _ j (fun m _ => hall _ m)

end GroupOptimization.GeneralDeltaIP.Triangular
