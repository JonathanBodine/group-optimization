import GeneralDeltaChallenges.TerminalLink

/-! # Uncrossing two failed covers in a linear linking problem

The target uses the original total rank throughout. Thus discarding a
column must still allow the final selection to span modulo Q.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Linking

open Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {A Q : Submodule (ZMod 2) K} {M H : Set K} {k : ℕ} {e : K}

/-- The unprocessed columns are M. Columns in H are already on both sides. -/
def Bound (A Q : Submodule (ZMod 2) K) (M H : Set K) (k : ℕ) : Prop :=
  ∀ U V : Submodule (ZMod 2) K, A ≤ U → Q ≤ V → lin H ≤ U → lin H ≤ V →
    (∀ x ∈ M, x ∈ U ∨ x ∈ V) →
    k + finrank (ZMod 2) (lin H) ≤ finrank (ZMod 2) U + finrank (ZMod 2) V

theorem insert_rank (ne : e ≠ 0) (H : Set K) :
    finrank (ZMod 2) (lin (insert e H)) ≤ finrank (ZMod 2) (lin H) + 1 := by
  have r := Submodule.finrank_sup_add_finrank_inf_eq (lin {e}) (lin H)
  rw [show finrank (ZMod 2) (lin {e}) = 1 from finrank_span_singleton ne] at r
  rw [lin, Submodule.span_insert]
  unfold lin at *
  omega

theorem Bound.step (h : Bound A Q (insert e M) H k) :
    Bound A Q M H k ∨ (e ∉ whole H Q ∧ Bound A Q M (insert e H) k) := by
  by_cases del : Bound A Q M H k
  · exact .inl del
  right
  unfold Bound at del
  push Not at del
  obtain ⟨U,V,au,qv,hu,hv,uv,duv⟩ := del
  have out : e ∉ whole H Q := by
    intro he
    apply duv.not_ge
    apply h _ _ au qv hu hv
    rintro x (rfl | hx)
    · exact .inr ((show whole H Q ≤ V from sup_le qv hv) he)
    exact uv x hx
  refine ⟨out, ?_⟩
  intro D F ad qf hd hf df
  have ed : e ∈ D := hd (Submodule.subset_span (Set.mem_insert _ _))
  have ef : e ∈ F := hf (Submodule.subset_span (Set.mem_insert _ _))
  have inc : lin H ≤ lin (insert e H) := Submodule.span_mono (Set.subset_insert _ _)
  have left := h (U ⊓ D) (V ⊔ F) (le_inf au ad) (qv.trans le_sup_left)
    (le_inf hu (inc.trans hd)) (hv.trans le_sup_left) (by
      rintro x (rfl | hx)
      · exact .inr (Submodule.mem_sup_right ef)
      rcases uv x hx with u | v
      · rcases df x hx with d | f
        · exact .inl ⟨u,d⟩
        exact .inr (Submodule.mem_sup_right f)
      exact .inr (Submodule.mem_sup_left v))
  have right := h (U ⊔ D) (V ⊓ F) (au.trans le_sup_left) (le_inf qv qf)
    (hu.trans le_sup_left) (le_inf hv (inc.trans hf)) (by
      rintro x (rfl | hx)
      · exact .inl (Submodule.mem_sup_right ed)
      rcases uv x hx with u | v
      · exact .inl (Submodule.mem_sup_left u)
      rcases df x hx with d | f
      · exact .inl (Submodule.mem_sup_right d)
      exact .inr ⟨v,f⟩)
  have r := insert_rank (show e ≠ 0 from fun eq ↦ out (eq.symm ▸ (whole H Q).zero_mem)) H
  have a := Submodule.finrank_sup_add_finrank_inf_eq U D
  have b := Submodule.finrank_sup_add_finrank_inf_eq V F
  omega

end GroupOptimization.GeneralDeltaIP.Terminal.Linking
