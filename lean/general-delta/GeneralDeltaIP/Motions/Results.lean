import GeneralDeltaIP.Motions.Mixed
import GeneralDeltaIP.HighLabels.Results

/-!
# Uniform high motions

With no reversible high root, use the zero subgroup. Otherwise choose
one or two axes, halve the prescribed length by midpoint rounding,
and read off the linear tags supplied on the resulting diagonal.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

namespace Motions

variable {G : Type} [AddCommGroup G] {A : Arm G} {m J : ℕ}

theorem trivial (none : ¬ ∃ t, Root t ∧ A.High m t) :
    Nonempty (Motion A m J) := by
  refine ⟨⟨⊥, 0, fun t rt ht ↦ (none ⟨t, rt, ht⟩).elim, ?_, ?_⟩⟩
  · intro x hx _
    rw [show x = 0 from hx]
    exact zero_attains A
  intro s a v _ low x hx _
  rw [show x = 0 from hx]
  refine ⟨a, ?_, ?_⟩
  · simpa using low
  simp

end Motions

theorem motions : Motions := by
  intro g J hg
  obtain ⟨r, bound, labels⟩ := highLabels g (2*J+2) hg
  refine ⟨2*r, by omega, ?_⟩
  intro G _ _ card A quiet
  by_cases active : ∃ t, Root t ∧ A.High (2*r) t
  · obtain ⟨t, rt, ht⟩ := active
    obtain ⟨D⟩ := Motions.frame rt ht
    obtain ⟨a, b, v, w, _, att⟩ := labels card A D.t D.s quiet D.basis
      (Motions.diagonal D.ht D.hs)
    exact D.make quiet (by omega) (D.price a b v w) (D.linear a b v w att)
  exact Motions.trivial active

end GroupOptimization.GeneralDeltaIP.Packing
