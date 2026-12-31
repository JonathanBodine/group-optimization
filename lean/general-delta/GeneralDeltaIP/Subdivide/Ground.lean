import GeneralDeltaIP.Subdivide.Graph

/-!
# Paths to ground after division

An unchanged link lifts to one step and a divided link to two.
Every new literal is linked to a retained endpoint. These links
also apply when an endpoint is fixed, since grounding uses the
whole wiring rather than its graph on nonfixed literals.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

namespace Wiring.Division

variable {V : Type} {N : ℕ} {D : Wiring V N} {i j : Fin N} {x y : V}

private theorem unchanged (ne : j ≠ i) (link : D.Link j x y) :
    (D.divide i).Link j.succ (.inl x) (.inl y) := by
  simpa [Link, Goes, divide, ne] using link

private theorem halves (D : Wiring V N) (i : Fin N) (b : Bool) :
    ∃ j k, (D.divide i).Link j (.inl (src D i b)) (.inr b) ∧
      (D.divide i).Link k (.inr b) (.inl (dst D i b)) := by
  cases b with
  | false =>
    refine ⟨i.succ, 0, Or.inl (Or.inr ?_), Or.inl (Or.inr ?_)⟩ <;>
      simp [src, dst, divide]
  | true =>
    refine ⟨0, i.succ, Or.inl (Or.inl ?_), Or.inl (Or.inl ?_)⟩ <;>
      simp [src, dst, divide]

private theorem divide_link (link : D.Link i x y) :
    ∃ b j k, (D.divide i).Link j (.inl x) (.inr b) ∧
      (D.divide i).Link k (.inr b) (.inl y) := by
  have forward {u v : V} (goes : D.Goes i u v) :
      ∃ b j k, (D.divide i).Link j (.inl u) (.inr b) ∧
        (D.divide i).Link k (.inr b) (.inl v) := by
    rcases goes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨true, halves D i true⟩
    exact ⟨false, halves D i false⟩
  rcases link with pos | neg
  · exact forward pos
  obtain ⟨b, j, k, left, right⟩ := forward neg
  exact ⟨b, k, j, Or.symm right, Or.symm left⟩

theorem lift_rooted (i : Fin N) {m : ℕ} (path : D.Rooted m x) :
    ∃ n ≤ 2*m, (D.divide i).Rooted n (.inl x) := by
  induction path with
  | root fixed => exact ⟨0, by omega, .root (congrArg Sum.inl fixed)⟩
  | @step m u v e link _ ih =>
    obtain ⟨n, le, tail⟩ := ih
    by_cases eq : e = i
    · subst e
      obtain ⟨_, _, _, first, second⟩ := divide_link link
      exact ⟨n+2, by omega, .step first (.step second tail)⟩
    exact ⟨n+1, by omega, .step (unchanged eq link) tail⟩

theorem grounded {A : ℕ} (ground : D.Grounded A) (i : Fin N) :
    (D.divide i).Grounded (2*A+1) := by
  have old (v : V) : ∃ n ≤ 2*A, (D.divide i).Rooted n (.inl v) := by
    obtain ⟨m, hm, path⟩ := ground v
    obtain ⟨n, le, lift⟩ := lift_rooted i path
    exact ⟨n, by omega, lift⟩
  rintro (v | b)
  · obtain ⟨n, le, path⟩ := old v
    exact ⟨n, by omega, path⟩
  obtain ⟨_, _, first, _⟩ := halves D i b
  obtain ⟨n, le, path⟩ := old (src D i b)
  exact ⟨n+1, by omega, .step (Or.symm first) path⟩

end Wiring.Division

theorem divideGround : DivideGround := fun _ i ground ↦ Wiring.Division.grounded ground i

end GroupOptimization.GeneralDeltaIP.Gain
